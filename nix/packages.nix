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

      testRunner = pkgs.idris2Packages.buildIdris {
        ipkgName = "tests";
        src = ./../tests;
        idrisLibraries = [ ];
        meta.mainProgram = "runtests";
      };
    in
    {
      _module.args.rubiksCubePkg = rubiksCubePkg;

      packages = {
        default = rubiksCubePkg.executable;

        runtests = testRunner.executable;

        ci = pkgs.buildEnv {
          name = "ci";
          paths = [ rubiksCubePkg.executable ];
        };
      };

      checks.golden = pkgs.runCommand "golden" { } ''
        cp -r ${./../tests} tests
        chmod -R u+w tests
        cd tests
        ${testRunner.executable}/bin/runtests ${rubiksCubePkg.executable}/bin/verified-rubiks-cube
        touch $out
      '';
    };
}
