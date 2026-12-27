# 全次元の一次以下フーリエ重みの下界 1261/2000

任意の次元で、実アフィン形式の符号を取る関数 $f$ に対し、独立な一様符号 $x_i$ を用いて

$$
W^{\le 1}(f)=(\mathbb E f)^2+\sum_i(\mathbb E[x_i f])^2\ \ge\ \frac{1261}{2000}=0.6305
$$

を Lean 4 で証明しました。アフィン形式がゼロになる点の値は一律に $+1$ です。次元の下限、係数の正則性、零点がないことを仮定しません。$2/\pi$ 予想および先行記録の優先性はこの証明の対象外です。

## 最終定理と確認方法

`Fourier.lean` の名前空間は `Books.AnalysisOfBooleanFunctions` です。大文字の `Goal1261` は前版から変わらない命題の定義で、小文字の `goal1261` がその証明です。

```lean
theorem goal1261 : Goal1261 :=
  Fourier.reduce_to_two_estimates Fourier.slice_control Fourier.product_control

theorem degree_1_weight_1261_2000 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : IsLTF f) :
    1261 / 2000 ≤ fourierWeightLE 1 f := goal1261 f hf
```

| 確認箇所 | 証明した内容 |
|---|---|
| `Fourier/Phase1/Complete.lean` | `all_ties` が全309行を扱い、`slice_control` が第1の条件を満たします。 |
| `Fourier/Phase3/Complete.lean` | `Batch.gathered` で元の木と検証した入力列を照合し、`product_control` が第2の条件を満たします。 |
| `Fourier/Reduction.lean` | 前版の `Fourier.lean` とバイト一致する還元定理です。 |
| `Statements.lean` | 上記の型と最終証明項を表示し、末尾で関数の定義と二乗和を展開した式も直接型検査します。 |

前版の50個の下位モジュールはすべて保存しました。`logs/continuity.log` に各ファイルの照合結果があります。下位モジュール中の「後で証明する」というコメントや `Remaining`、`unverified` は還元途中の命題を指します。最終定理に残る未証明条件はありません。

## 定義と入力

[Google DeepMind の Degree1Weight.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Books/AnalysisOfBooleanFunctions/Degree1Weight.lean) の main で参照したファイルの Git blob は `8e4c53ea6c347b62cc486a11804256ff96536947` です。`Fourier/Phase1/Cube.lean` に `fourierCoeff`、`fourierWeightLE`、`IsLTF` を同じ名前空間で収録しました。`Cube (Fin n)` は Fin n から ZMod 2 への関数型の略記です。上流プロジェクトの import や比較ツールの実行は行っていません。`weight_eq` が、空集合と一元集合による定義を平均と一次相関の二乗和に書き換えます。

入力は `data/fourier_certificate.json`、77,208 バイトです。SHA-256 は `fd950509815f9920df719758b67e36f77c895c76e30f1852127c219dead971fb` です。最上位は `weights`、`scores`、`tree` です。葉はすべて null です。どの多項式と周波数別上界を使うかという情報は含まれていないため、候補を再計算しました。

## ビルドと監査

Lean 4.37.0、Mathlib v4.37.0 を使います。Mathlib のリビジョンは `lake-manifest.json` の `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` です。Elan が使える環境でリポジトリ直下から実行します。

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean Statements.lean
lake env lean Audit.lean
```

ビルドは同梱の Lean ソースを使用します。Python は不要です。メモリに制約があれば並列数を1または2に設定できます。以下は Python 3.10 以降の標準ライブラリを使う任意の監査手順です。ビルド時間も再計測する場合は、プロジェクトのビルドキャッシュがない展開直後に通常の `lake build` の代わりに1行目を実行します。

```sh
LEAN_NUM_THREADS=3 python3 scripts/measure.py > logs/build.log 2>&1
python3 scripts/audit.py
python3 scripts/module_logs.py
python3 scripts/reproduce.py
```

`module_logs.py` は全モジュールのビルド行を含むログを使います。差分ビルドのログでは全件を抽出できません。`reproduce.py` は一時ディレクトリで整数証明書と接続部を再生成し、102個の Lean ファイルをバイト比較します。探索用の `witnesses.py` には浮動小数点演算があり、異なる環境では候補の丸めが変わる可能性があります。配布済みの整数候補と補助データは Lean が検査し、Python の計算結果を証明の仮定には使いません。

### 今回の検証記録

| 項目 | 結果 |
|---|---|
| `lake build` | 自作180モジュールを空のプロジェクトキャッシュから再ビルド。終了コード0、エラー0件、警告0件 |
| 計測 | 3並列、実時間339.554秒、単一プロセス最大RSS 2,277,140 KiB（約2.17 GiB） |
| `#print axioms` | 公開833件、非公開37件、計870件。178件は公理依存なし、ほか692件は標準3公理の部分集合のみ |
| 最終定理と主要補題 | `goal1261`、`degree_1_weight_1261_2000`、`slice_control`、`product_control` はいずれも `propext`、`Classical.choice`、`Quot.sound` のみ |
| 禁止トークン | `Audit.lean`、`Statements.lean` を含む182ファイルで0件 |

試行時の4並列・62チャンク構成では負荷の高い4チャンクが終了コード137で停止しました。これらは2並列で成功し、最終版では処理量に応じて88チャンクに分割しました。上の計測値は最終構成で1回の `lake build` を通した結果です。依存の準備、監査、生成スクリプトの実行時間は含みません。

- `logs/build.log` と `logs/modules/` に一括ビルドの全出力とモジュールごとの記録があります。Linux の `ru_maxrss` は個別プロセスの最大 RSS です。併記したプロセス群の RSS 合計は100ミリ秒間隔の標本で、共有領域を重複計上します。
- `logs/axioms.log` は公開・非公開の全定理と補題の依存を収録します。`logs/statements.log` の末尾では主要宣言を再確認しています。`logs/summary.log` と `logs/tokens.log` は集計です。
- `logs/replay.log` は Lean 同梱の `leanchecker` で `Fourier.Phase1.Complete`、`Fourier.Reduction`、`Fourier.Phase3.Complete` の3モジュールを順番に再検査した記録です。各モジュールの import 済み環境から新しい宣言を再検査しています。
- `logs/regenerate.log` は JSON と再生成結果の照合記録です。候補の探索をやり直しても、元の多項式の選択や周波数ごとの値を変更する必要はありませんでした。
- 検証機では既存の Lean、Mathlib および推移的依存のキャッシュを利用しました。配布物は環境固有のパス設定とキャッシュを含みません。ネットワークからの依存の新規取得は検証していません。

## Phase 1　正規化とブロック評価

`Normalize` で有限個の零点の扱いを保存する正の微小シフトを構成し、独立符号を追加して定数項を一次相関に含めます。符号反転と座標の並べ替え、ノルムの正規化、零追加を行い、反例があれば次元144以上の降順非負単位ベクトルを得ます。`Bad.bounds` は各 $i$ について

$$
a_i\le F(a)\le \sqrt{\sum_j \operatorname{corr}(g,j)^2}
< \sqrt{1261/2000}<4/5
$$

を与えます。`Khintchine` は立方体の偶関数の分散評価を用いて一次絶対モーメントの下界を証明します。`PairCut.reduce_pair` は零追加前の次元による帰納法で先頭2項の和が 1.182 未満のケースに還元します。`Quad.prefix4` はその条件下で先頭4項の和が 1.842 未満であることを証明します。

`Projection.project` は、方向 $\nu$ に対する支持関数の評価が与えられたとき、$0\le C\le a\cdot\nu$ に対して必要な射影不等式を与えます。`project_moments` は同点集合の項と非同点での偏りを明示します。

`BlocksData`、`BlocksCoverage`、`BlocksReal` は全309行の対象範囲、厳密な有理数判定、実数のしきい値不等式を検証します。`BlockDist`、`BlockMoment`、`HeavyMoment`、`Symmetry`、`Tie` で二項分布と符号の交換対称性を用いて、$F(\nu)$ と符号付き線形項を実際の立方体上の期待値として証明します。$\nu$ は先頭 $h$ 成分が2、次の $k$ 成分が1、残りが0です。$d=4h+k$、$C=c/10^6$ です。

### 同点集合の下界

$A=a\cdot\nu$、$B$ を符号付き線形項 `blockLinear`、$S^2$ を `Row.scoreSq` とします。`Fourier.all_ties` は $\sum a_i^2=1$、行の所属、$h+k\le m$ だけから以下の `Blocks.TieBound` を示します。

$$
\frac{A F(\nu)}d-B+\sqrt{1-A^2/d}\, S
\le \mathbb E\left[\mathbf 1_{\nu\cdot x=0}\,|a\cdot x|\right].
$$

| 行の型 | 件数 | 証明の要点 |
|---|---:|---|
| $e=-1$ | 28 | `one_heavy_tie` が2座標を除いた平衡集合の評価を使用 |
| $h=0$ | 70 | `zero_tie` が平衡集合の評価と線形項の相殺を使用 |
| $e>0$ | 186 | `Match.positive` が反対符号の組の置換、独立符号の Khintchine 不等式、ノルムの凸性を使用 |
| $e=-2$ | 11 | `two_heavy_tie` が重い2符号の和が0の場合と絶対値が2の場合を分離し、平衡集合と条件付き平均を使用 |
| $k=2$ | 14 | 前版の `two_slice` と `tie_iff` を適用 |

共通部分は `Balance.even_gap` と `Balance.balanced` です。平衡集合の座標交換と独立な尾部符号の反転から作ったラプラシアンに対し、全符号反転で不変な関数の分散を定数 $4(k-1)$ で評価します。絶対値によるエネルギーの減少を用いると、中心化した二乗和 $V(c)=\sum c_i^2-(\sum c_i)^2/k$、尾部 $t$、定数項 $s$ について、平衡集合での条件付き絶対平均は

$$
\sqrt{\frac{k(k-2)}{2(k-1)^2}V(c)+\frac{\|t\|^2+s^2}2}
$$

以上です。Lean の式では両辺に平衡集合の確率を掛けています。

### $e=-1$ の半径

全28行で $h=1$、偶数 $k\ge6$ です。軽い符号の和が $\pm2$ になるため、多数側の異なる2座標を順序付きで取り除くと、残る $k-2$ 座標は平衡になります。同じ符号列を数える重複度は $k(k+2)/4$ です。`Omit.omit_two` と `Omit.shifted` がこの平均と射影評価を組み合わせます。$p=\Pr[\nu\cdot x=0]$、$D$ を重い係数から軽い係数の平均の2倍を引いた値とすると、同点集合の寄与は

$$
p\sqrt{\frac{\alpha_k^2 V(c)+(k-2)D^2/k+\|t\|^2}2},
\qquad
\alpha_k=\frac{\sqrt{(k-2)(k-4)}+2\sqrt{k-2}/k}{k-1}
$$

以上です。対比成分に現れる $(k-2)/k$ が元の `Row.radiusSq` の補正係数です。`Blocks.shift_radius` は $\sqrt{k-4}$ の千分の一単位の切り下げを検証し、$\mathrm{ellSq}\le p^2\alpha_k^2/2$ を導きます。従って `Row.ellSq` も元のまま使えます。

## Phase 2　余弦多項式と積

`Fourier.Poly.polynomial_bound` は、次数 24、30、36、40、46、54、60 の全7行について、すべての実数 $y$ で次を証明します。

$$
\sum_{j=1}^{d} c_j\bigl(1-\cos(\pi j y/5)\bigr)\le |y|+6\cdot10^{-7}.
$$

係数は JSON の整数を $10^9$ で割ったものです。区間 $[0,5]$ の 16,001 端点を4モジュールに分け、7行分の 112,007 評価をカーネルで確認しました。36ビットずつの表を整数計算と照合し、7行の同時計算で桁上がりが起きないことを `Unpack` で証明しました。端点の誤差は $10^{-7}$、幅 $1/3200$ での補間には二階の剰余評価を使います。`Trig.pi_interval` は余弦の零点を Taylor 評価で挟み、$3.14159265358\le\pi\le3.14159265360$ を導きます。指定の Machin 公式は使用していません。端点の余弦には18次と12次の片側評価を使用します。

`Characteristic` は独立符号の期待値を余弦積に変換します。`Regular` は正規化後の全係数が $5/42$ 以下のとき、次数40の行を使って一括評価します。それ以外では正規化ベクトルに対するブロック評価と以下の有限木を使用します。

## Phase 3　有限木から実係数上の評価まで

`Tree` と `Data` は前順走査の8,369節点を読み替えた木を検証します。負の軸番号 −1 は次の座標の導入、非負の番号は既存の座標の分割として実装しました。しきい値は百万分の一単位です。`Fourier.Cert.real_tree_sound` では、実係数を丸めず、分割境界で少なくとも一方の子の閉区間に係数が入ることを証明します。

| 葉の分類 | 件数 | 検証結果 |
|---|---:|---|
| 先頭2項の下限 | 47 | 反例の条件と矛盾 |
| 先頭4項の下限 | 157 | 同上 |
| 二乗和の超過 | 49 | 単位ノルムと矛盾 |
| 上下端の逆転 | 4 | 区間に実数が入らない |
| 余弦積による評価 | 3,928 | 木との対応、加重和、実係数上の積の評価を全件検証 |
| 合計 | 4,185 | 節点数、葉数、分岐条件、分類を検証 |

候補の次数別の件数は順に 1,189、1,641、675、343、64、11、5 です。`Fourier.Cert.frequency_count` がこの候補での周波数別項数の合計 119,624 を検証します。各整数 $v$ は基数 100,000,001 で各周波数の候補値 $D_j$ を格納します。`arithmetic_ok` が全件の形状と

$$
\sum_j (10^9 c_j) D_j \ge 79\,404\,160\,000\,000\,000
$$

を確認します。正規化とブロック上界などの `Batch.Ready` の条件を満たし、各箱に入る実係数に対して `Batch.every_item` が証明する不等式は

$$
D_j \le 10^8\left(1-\prod_i\cos(\pi j a_i/5)\right)
$$

です。`Poly.F_large` が $F(a)\ge0.7940416-0.0000006=0.794041>\sqrt{1261/2000}$ を導くため、正規化された反例は存在しません。

### 周波数ごとの検証

前版の `BoxBound.digit` だけでは119,624項のうち117,171項が残っていました。今回は全項を改めて判定しました。以下の件数は補助スクリプトによる内訳で、合計項数と各項の不等式は Lean の証明です。

| 使った評価 | 項数 | 主な宣言 |
|---|---:|---|
| 候補値が0 | 45 | `Batch.zero_digit` |
| 小角の単調性 | 17,892 | `Trig.prod_small`、`Sharp.small_sound` |
| 区間から整数までの距離と尾部 | 48,190 | `Sharp.sharp_box`、`Sharp.bound_sound` |
| 最近整数ベクトル | 53,497 | `Nearest.bounded_label`、`Batch.near_sound` |

一般の区間評価には、`BoxBound.sharp_product` の尾部の傾きを百万分の一単位から $10^{-12}$ 単位に細かくした `Sharp.sharp_box` を証明して使用しました。余弦は12次の片側 Taylor 評価で $10^{12}$ 倍し、指数関数は $10^{16}$ 倍した固定小数点で25回の二乗を上向きに丸めます。積を取った後で整数の上界に直します。

最近整数の場合、積が正なら半整数での同点が起きず、1の個数 $k$ は偶数です。$d=4h+k>144$ は一括評価します。残りは `Window.sound` が $h$ と $h+k$ を、`Radial.sound` が $d$ を制限します。`Batch.sweep_sound` が必要なすべての組を覆うことを示します。延べ373,132組のうち315,932組はブロック表等、49,842組は上端の和、7,358組は $d\le24$ で `Trig.score_cauchy` に正の試行尺度を渡す評価です。

### 全葉との接続

`Chunks/Chunk000.lean` から `Chunk087.lean` までで各入力と補助整数を `decide +kernel` により検証します。先頭24モジュールが各16葉、次の16モジュールが各32葉、その後47モジュールが各64葉、最後が24葉です。`Batch.batch_sound` が判定結果から実数上の不等式を導きます。`Batch.gathered` は元の木、区間、多項式の行と候補整数から復元した入力列が各モジュールの入力列を連結したものと等しいことを検証します。`Batch.gather_sound` が元の木上の条件に戻すことで、`Fourier.product_control` を得ます。

`logs/leaf-diagnostics.csv` には全葉の前順走査番号と初期の箱評価、`logs/products.csv` には余弦評価を使う葉だけを同じ順で並べた内訳を収録しました。前者の `class` が `products` の行と後者を順に対応させてください。葉と積評価の番号は1始まり、多項式とチャンクの番号は0始まりです。`integer_excess` は整数加重和と判定しきい値の差です。
