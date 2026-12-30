# Developer Guide

## Commands

- `nix fmt` - Format code
- `nix flake check` - Run checks (format, lint)
- `nix build` - Build the web page into `result/`

## Deployment

Pushing to `main` builds `.#site` and publishes it to GitHub Pages (`.github/workflows/pages.yml`).
