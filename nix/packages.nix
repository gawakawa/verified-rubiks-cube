{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    let
      algebraPkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "algebra";
        src = inputs.idris2-algebra;
        version = "0.0.1";
        idrisLibraries = [ ];
      };

      # Define the package using buildIdris (nixpkgs recommended)
      rubiksCubePkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "verified-rubiks-cube";
        src = ./..;
        idrisLibraries = [ algebraPkg ];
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
