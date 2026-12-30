# Developer Guide

## Commands

- `nix fmt` - Format code
- `nix flake check` - Run checks (format, lint, golden tests)
- `nix build` - Build the project

## Golden Tests

Update `expected` in `tests/` after `nix build`:

```sh
cd tests
nix run .#runtests -- "$(realpath ../result)/bin/verified-rubiks-cube" --interactive
```

`--only flip001` selects tests by name.
