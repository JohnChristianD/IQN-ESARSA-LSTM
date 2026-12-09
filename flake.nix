{
  description = "Self-contained affine learner, checked and extracted with Agda2HS";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/2074cc672349f14240fb7ea90d509e0b643e9dd4";
    agda2hs-upstream = {
      url = "github:jespercockx/agda2hs/2f89c9adc5018aa34bf4ed715750d30c088fdcb7";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { nixpkgs, agda2hs-upstream, ... }:
    let
      # Pinned TypeTopology source supplies the proved Corollary 4.5/4.6
      # continuity results; it has no Agda standard-library dependency.
      typeTopologySrc = builtins.fetchGit {
        url = "https://github.com/martinescardo/TypeTopology.git";
        rev = "83a186e9297a49b650eb052951241ce819eb4604";
      };
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
      pkgsFor = system: import nixpkgs { inherit system; };

      ghcFor = system:
        let pkgs = pkgsFor system;
        in (pkgs.haskellPackages.ghcWithPackages.override {
          useLLVM = false;
        }) (ps: [ ps.ieee754 ps.vector ]);

      # All interactive and CI invocations use the same native GHC flags.
      ghcCommandFor = system:
        let
          pkgs = pkgsFor system;
          ghc = ghcFor system;
        in pkgs.writeShellApplication {
          name = "ghc";
          runtimeInputs = [ ghc ];
          text = ''
            exec ${ghc}/bin/ghc -O0 -fasm -XForeignFunctionInterface "$@"
          '';
        };

      baseLibFor = system:
        agda2hs-upstream.packages.${system}.base-lib;

      toolFor = system:
        (agda2hs-upstream.packages.${system}.agda2hs).withPackages {
          pkgs = [ (baseLibFor system) ];
          ghc = ghcFor system;
        };

      agda2hsCommand = system:
        let
          pkgs = pkgsFor system;
          tool = toolFor system;
          baseLib = baseLibFor system;
          ghc = ghcFor system;
        in
        pkgs.writeShellApplication {
          name = "agda2hs";
          runtimeInputs = [
            tool
            baseLib
            ghc
            pkgs.coreutils
            pkgs.findutils
            pkgs.gnugrep
          ];
          text = ''
            base_lib_file="$(find "${baseLib}" -name '*.agda-lib' -print -quit)"
            if [[ -z "$base_lib_file" ]]; then
              echo "agda2hs base library descriptor not found" >&2
              exit 1
            fi

            base_root="$(dirname "$base_lib_file")"
            cache_root="''${XDG_CACHE_HOME:-$HOME/.cache}/agda2hs-base/$(basename "$base_root")"
            if [[ ! -f "$cache_root/.cache-source" ]] || [[ "$(cat "$cache_root/.cache-source" 2>/dev/null || true)" != "$base_root" ]]; then
              tmp_root="''${cache_root}.tmp"
              rm -rf "$tmp_root"
              mkdir -p "$(dirname "$cache_root")" "$tmp_root"
              cp -RL "$base_root/." "$tmp_root/"
              chmod -R u+rwX "$tmp_root"
              printf '%s\n' "$base_root" > "$tmp_root/.cache-source"
              rm -rf "$cache_root"
              mv "$tmp_root" "$cache_root"
            fi

            version="$(${tool}/bin/agda2hs --disable-backend --numeric-version)"
            data_root="''${XDG_CACHE_HOME:-$HOME/.cache}/agda-data/$version"
            mkdir -p "$data_root"
            export Agda_datadir="$data_root"

            if [[ ! -d "$Agda_datadir/lib/prim" ]]; then
              ${tool}/bin/agda2hs --disable-backend --setup
            fi

            exec ${tool}/bin/agda2hs \
              --config "${./.ci/agda/agda2hs.yaml}" \
              -i "$cache_root" -i . -i "${typeTopologySrc}/source" "$@"
          '';
        };

      isDoc = name:
        builtins.match ".*\\.(md|markdown|rst|adoc|org)$" name != null;

      walkDocs = dir: prefix:
        let entries = builtins.readDir dir;
        in builtins.concatLists (builtins.attrValues (builtins.mapAttrs
          (name: kind:
            let path = if prefix == "" then name else "${prefix}/${name}";
            in if kind == "directory" then
              walkDocs (dir + "/${name}") path
            else if isDoc name then [ path ] else [ ])
          entries));
    in
    {
      checks = forAllSystems (system:
        let
          pkgs = pkgsFor system;
          violations = builtins.filter (path: path != "README.md")
            (walkDocs ./. "");
        in {
          documentation = assert violations == [];
            pkgs.runCommand "documentation-policy" { } "mkdir -p $out";
        });

      packages = forAllSystems (system:
        let command = agda2hsCommand system;
        in {
          agda2hs = command;
          default = command;
        });

      apps = forAllSystems (system:
        let command = agda2hsCommand system;
        in {
          agda2hs = {
            type = "app";
            program = "${command}/bin/agda2hs";
          };
          default = {
            type = "app";
            program = "${command}/bin/agda2hs";
          };
        });

      devShells = forAllSystems (system:
        let
          pkgs = pkgsFor system;
          ghc = ghcCommandFor system;
          command = agda2hsCommand system;
        in {
          agda-ci = pkgs.mkShell {
            packages = [ command ghc pkgs.agda pkgs.stdenv.cc ];
          };
          default = pkgs.mkShell {
            packages = [ command ghc ];
          };
        });
    };
}
