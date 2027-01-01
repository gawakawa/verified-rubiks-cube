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

- Drag a layer to turn it. Drag outside the cube to rotate the view.
- Scramble turns the cube 20 times at random. Solve plays the solver's moves one by one.

The page keeps only the current state of the cube, not the moves, so the solver solves from that state alone.

## Directory Structure

```
.
├── src/                          Idris2 source: definitions, proofs and the solver
│   ├── VerifiedRubiksCube/
│   │   ├── Algebra/
│   │   ├── Logic/
│   │   ├── Cube/
│   │   └── Solver/
│   │       └── Solve.idr         solve, with a proof that its moves solve the cube
│   └── Main.idr                  functions exported to JavaScript
├── web/                          the page that draws the cube
├── docs/DESIGN.md                design and proof outline
└── nix/                          Nix configuration
```
