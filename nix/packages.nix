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

      packages = rec {
        # The files in web/ and the JavaScript compiled from Idris2, in one directory
        site = pkgs.runCommand "site" { } ''
          mkdir -p $out
          cp -r ${./../web}/. $out/
          cp ${rubiksCubePkg.executable}/bin/verified-rubiks-cube.js $out/
        '';

        default = site;

        ci = site;
      };
    };
}
