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
