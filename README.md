# verified-rubiks-cube

## Overview

Idris2 で書いた、証明つきのルービックキューブソルバー。正しい形のどのキューブにも、完成形にする有限の手順があることを型として証明している。何を証明したかは `docs/DESIGN.md` にまとめてある。

## Usage

混ぜる手順を 1 行で渡すと、それを解く手順を出力する。手は `R`（右の面を時計回りに 90 度）、`R'`（反時計回り）、`R2`（180 度）の形で書き、面は U（上）、D（下）、R（右）、L（左）、F（前）、B（後）で表す。

```sh
nix build
./result/bin/verified-rubiks-cube R U R\' U\'
```

引数を渡さないと、標準入力の各行を解く。

## Directory Structure

```
src/
  Configuration.idr  ピースの配置と、面を回す操作（仕様）
  WellFormed.idr     正しい形のキューブの条件（仕様）
  RubiksCube.idr     配置と、条件を満たす証明の組（仕様）
  Preservation.idr   面を回しても条件が保たれることの証明
  MoveTable.idr      ピースを 1 個ずつそろえる手順の表
  Progress.idr       表の手順で次のピースもそろうことの証明
  Solve.idr          最終命題 solve
  Main.idr           実行ファイルの入口
```
