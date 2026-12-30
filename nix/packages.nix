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

      elabUtilPkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "elab-util";
        src = inputs.idris2-elab-util;
        version = "0.6.0";
        idrisLibraries = [ ];
      };

      finitePkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "finite";
        src = inputs.idris2-finite;
        version = "0.5.0";
        idrisLibraries = [ elabUtilPkg ];
      };

      # Define the package using buildIdris (nixpkgs recommended)
      rubiksCubePkg = pkgs.idris2Packages.buildIdris {
        ipkgName = "verified-rubiks-cube";
        src = ./..;
        idrisLibraries = [
          algebraPkg
          finitePkg
        ];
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
