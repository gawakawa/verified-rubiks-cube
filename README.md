# verified-rubiks-cube

## Overview

A Rubik's cube solver with a proof of total correctness.

## Features

- Idris2 types prove that the moves the solver returns always bring the cube back to solved.
- You can watch the solver solve the cube move by move in the browser. It solves both a cube scrambled at random and a cube you scrambled by turning faces yourself.

## Prerequisites

- Nix (with flakes enabled)

## Usage

Open https://gawakawa.github.io/verified-rubiks-cube/.

- Drag a face to turn it. Drag outside the cube to rotate the view.
- Scramble turns the cube 20 times at random. Solve plays the solver's moves one by one.

The page keeps only the current state of the cube, not the moves, so the solver solves from that state alone.

## Directory Structure

```
.
├── docs
│   └── DESIGN.md
├── nix
├── src
│   ├── Configuration.idr
│   ├── Cyclic.idr
│   ├── Decidability.idr
│   ├── Main.idr
│   ├── MoveTable.idr
│   ├── Permutation.idr
│   ├── Progress.idr
│   ├── RubiksCube.idr
│   ├── Solvable.idr
│   ├── Solve.idr
│   ├── WellFormed.idr
│   └── WellFormedIffSolvable.idr
├── web
│   ├── index.html
│   ├── main.js
│   └── style.css
├── flake.nix
└── verified-rubiks-cube.ipkg
```
