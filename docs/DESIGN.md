# Design

## 証明したこと

`Solve.solve` の型が、このプログラムが証明した命題である。

```idris
solve : (cube : RubiksCube) -> (moves : List Move ** turnAll moves cube.config = Configuration.solved)
```

`RubiksCube` は、キューブ全体の状態と、その状態が `WellFormed` を満たすことの証明の組である。証明は 0 を付けて持つので、実行時には消え、`solve` は証明の中身を使えない。

`WellFormed` は、回転で保たれることと、完成形が満たすことも証明してある（`Preservation.turnKeepsWellFormed`、`WellFormed.solvedIsWellFormed`）。完成形から面を回してたどり着ける状態はどれも `WellFormed` を満たし、`WellFormed` を満たす状態はどれも `solve` で完成形に戻せる。どのファイルにも、穴、`believe_me`、`assert_total` はない。

## 証明していないこと

証明が保証するのは、`Configuration.idr` に書いたキューブのモデルについての主張だけである。`rotate` の表や `solved` の並びが実物のキューブと合っているかは、人が実物と見比べて確かめる。`rotate` は、面を外から見て反時計回りに 90 度回したときの変化を表す。手の列の短さと、解く速さも証明の対象にしていない。

## ファイルの分け方

読み手が確かめる仕様と、型検査に任せる証明とで、ファイルを分けている。

```
Configuration ─┬─ WellFormed ─┬─ RubiksCube ───┐
               │              └─ Preservation ─┼─ Progress ── Solve ─ Main
               └─ MoveTable ────────────────────┘
```

仕様は `Configuration.idr`（ピースの状態、面を回したときの状態の変化、完成形）、`WellFormed.idr`（正しい形のキューブの条件）、`RubiksCube.idr` の 3 つで、何を証明したかはこの 3 つと `solve` の型を読めば分かる。

証明は次の 4 つである。

| ファイル           | 示すこと                                                                |
| ------------------ | ----------------------------------------------------------------------- |
| `Preservation.idr` | 面を回しても `WellFormed` が保たれる                                    |
| `MoveTable.idr`    | ピースを 1 個そろえる手の表。ピースの状態ごとに 1 行                    |
| `Progress.idr`     | `WellFormed` で先頭から n 個がそろっていれば、表の手で n+1 個目もそろう |
| `Solve.idr`        | `Progress` を 20 回つないで、完成形にする                               |

## 解き方

20 個のピースを、下段のエッジピース、下段のコーナーピース、中段のエッジピース、上段のエッジピース、上段のコーナーピースの順に 1 個ずつそろえる。そろえるとはピースの状態を完成形での状態にすることである。次のピースが取りうる状態ごとに、そのピースをそろえ、先にそろえたピースを元に戻す手の列を `MoveTable.idr` に載せてある。各行が正しいことと、取りうる状態がどれも表に載っていることは、計算で確かめている。

最後の 3 個（上段の最後のエッジピースと、最後の 2 個のコーナーピース）では、面を回すだけではたどり着けない状態が、ピースの並びとしては残る。それらは `WellFormed` の条件（シールの交換回数の偶奇、ひねりの合計、ピースの交換回数の偶奇）で起きないことを示し、表には載せていない。
