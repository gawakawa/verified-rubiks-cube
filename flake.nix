{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    git-hooks-nix = {
      url = "github:cachix/git-hooks.nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    idris2-algebra = {
      url = "github:stefan-hoeck/idris2-algebra";
      flake = false;
    };
    idris2-finite = {
      url = "github:stefan-hoeck/idris2-finite";
      flake = false;
    };
    idris2-elab-util = {
      url = "github:stefan-hoeck/idris2-elab-util";
      flake = false;
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [
        inputs.treefmt-nix.flakeModule
        inputs.git-hooks-nix.flakeModule
        ./nix
      ];
    };
}
