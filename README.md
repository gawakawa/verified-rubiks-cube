# verified-rubiks-cube

## Overview

Idris2 で書いた、証明つきのルービックキューブソルバー。正しい形のどのキューブにも、完成形に戻す有限の手の列があることを型として証明している。何を証明したかは `docs/DESIGN.md` にまとめてある。

## Usage

混ぜる手の列を 1 行で渡すと、それを完成形に戻す手の列を出力する。手は Singmaster 記法で、`R`（右の面を時計回りに 90 度）、`R'`（反時計回りに 90 度）、`R2`（180 度）の形で書く。回す向きはその面を外から見て決める。面は U（上）、D（下）、R（右）、L（左）、F（前）、B（後）で表す。

```sh
nix build
./result/bin/verified-rubiks-cube R U R\' U\'
```

引数を渡さないと、標準入力の各行を解く。

## Directory Structure

```
src/
  Configuration.idr  キューブの状態と、面を回したときの状態の変化（仕様）
  WellFormed.idr     正しい形のキューブの条件（仕様）
  RubiksCube.idr     状態と、条件を満たす証明の組（仕様）
  Preservation.idr   面を回しても条件が保たれることの証明
  MoveTable.idr      ピースを 1 個ずつそろえる手の表
  Progress.idr       表の手で次のピースもそろうことの証明
  Solve.idr          最終命題 solve
  Main.idr           実行ファイルの入口
```
