_: {
  perSystem =
    { pkgs, ... }:
    let
      # Define the package using buildIdris (nixpkgs recommended)
      rubiksCubePkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "verified-rubiks-cube";
        src = ./..;
        idrisLibraries = [ ];
      };
    in
    {
      _module.args.rubiksCubePkg = rubiksCubePkg;

      packages = {
        default = rubiksCubePkg.executable;

        ci = pkgs.buildEnv {
          name = "ci";
          paths = [ rubiksCubePkg.executable ];
        };
      };
    };
}
