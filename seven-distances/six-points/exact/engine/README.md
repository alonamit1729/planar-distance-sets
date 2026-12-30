# Exact certification for (6,7)

**Scope.** This standalone computation closes the sampled 1,280 keys. It does not claim a full proof of 1,653,764. Read Six67-exact.pdf for the mathematics and benchmark. There is no dependency on a Git checkout. The corrected total and all release rows remain untouched.

## Replay without C++, msolve or network access to the release

Use Linux, CPython 3.12 (tested 3.12.16) and python-flint 0.9.0. Install the dependency once. Run from this extracted directory. Keep assertions enabled. Adjust the number of workers for the host.

~~~sh
sha256sum --quiet -c SHA256SUMS
python -m pip install -r requirements.txt
python test.py
python sample.py | cmp - sample.txt
python summarize.py
python check.py -j 8 > replay.jsonl
python summarize.py replay.jsonl
~~~

The final command checks exact key coverage, class counts, per-root labels, exact representative indices and row correspondences against the archived replay, ignoring timings. A check job logs an exception as an unresolved record. **Require a successful summary**, even when the checker itself exits normally. A timeout never means empty. To reproduce the more expensive intrinsic key cross-check on the 65 selected words, run

~~~sh
python check.py -j 8 --portable portable.txt > with-keys.jsonl
python summarize.py with-keys.jsonl
python - <<'PY'
from summarize import load
a,b=load('with-keys.jsonl'),load('portable.jsonl')
assert {p for p,r in a.items() if r[8] is not None}==set(b)
assert all(a[p][8]==b[p][8] for p in b)
PY
~~~

## Inputs and independent checks

* [Pinned solver](https://github.com/alonamit1729/planar-distance-sets/blob/02e2005c11663950f112e9dd9bc1ae0737e5bd88/seven-distances/six-points/solve6.py) and [corrected result](https://github.com/alonamit1729/planar-distance-sets/blob/02e2005c11663950f112e9dd9bc1ae0737e5bd88/seven-distances/six-points/result.json). The new code follows its doubled Gram model and 27 exclusions. It replaces the three auxiliary inverses by polynomial identities valid on the open set and neither calls msolve nor trusts decimal approximations to prove root existence. It does not infer completeness from msolve boxes.
* Frozen sampling frame from Six67Pilot.zip, SHA-256 fda300e6f2853cd950bdf49123be047dbbfd567461a3ac2662c2e05b128d5630. The pilot's pinned solve6.py agreed with the requested source. universe.csv.gz is the original m4/universe24 table. Its fields are pattern, partition stabilizer, identically zero minor count, earlier five-point status (0 undecided, 1 finite bound, 2 empty), and a base diagnostic unused here. cohort.txt contains the 9,160 first-column keys from ledger.csv. No pilot counts enter the algebra for any sampled word. The frame is prior work, not re-proved here.
* As in the earlier feasibility estimate, exclude the cohort, the empty-by-restriction group and remaining zero-minor cases before sampling. Seeds and sizes are in sample.py. For the optional portable comparison, use random.Random(299).sample(A_sample,48) and random.Random(300).sample(B_sample,16) in sample-file order, then append any other sampled words with explicit rank assignments in the release. This adds one deliberate stress case. The 65 are not a timing sample for the entire portable calculation.
* [Corrected rigid6_7.txt.gz](https://github.com/alonamit1729/planar-distance-sets/releases/download/g7-six-points-v1/rigid6_7.txt.gz) has SHA-256 cbd7d48b042f8a8d0e2525c4c758ee8661bfd5b79d68775c8d732a56db6d598c, matching the release's SHA256SUMS at retrieval. Only the 4,145 matching lines are bundled, in release order. removed.txt contains the 24 removed lines from the pinned data/removed-from-v1.txt. To validate the slice and reproduce the full row accounting with the external file, run

~~~sh
python extract.py /path/to/rigid6_7.txt.gz sample.txt > extracted.txt
cmp extracted.txt release.txt
python reconciliation.py /path/to/rigid6_7.txt.gz
~~~

## What the certificate contains

Each proof.jsonl line is [group, original word, trials, CPU seconds, [derivation, recipe]]. The successful trial seed deterministically relabels the vertices, renames classes in order of appearance and changes the unit edge. Seed zero is the original word. The derivation lists generator indices [-1,j] among nonzero upper-triangular minors or earlier row pairs [i,j]. The recipe gives the power k, linear-form base m and relation degree. A zero m records a vanishing running product. Reductions and univariate data are recomputed, not accepted from the producer. Python integer monomial keys use degree times 2^56 minus six packed exponent bytes. The degree guard keeps component subtraction below the per-byte high bit. Leading monomial division always decreases the order. The proof only needs ideal membership. Omitting a useful pair may cause failure to find the relation but cannot justify a false one.

verified.jsonl lines are [group, original word, working word, seconds, counts, root labels, representatives, release OK, optional portable records]. Timings separate membership replay, roots and orbits, comparison, and optional work. Counts are complex support, real support, rejected with a negative square, rejected despite positive squares, collinear, accepted. Root labels use the zero-based real-root index, trace sign, and either the seven square signs on rejection or the seven class ranks plus a keep bit on acceptance. Each representative gives the least edge-rank word, root index, and matching zero-based row indices within the original release pattern. The original word, working chart, proof and chosen root specify an exact tuple. Cross-run IDs need the same recipe, or use the portable key.

For a concrete reconstruction, run the following in Python.

~~~python
from summarize import load
from algebra import eliminate
from generate import chart
from catalog import fast, catalogue
p='001123045420601'
g,p,tr,cost,rec=load('proof.jsonl')[p]
q,M=chart(p,tr[-1][0])
_,r,f,W=eliminate(q,*rec)
counts,items,labels=fast(q,r[1],f,W)
print(f,W,labels)
for word,index,root,ordered in items:
    print(word,index,root.a,root.b)
print([item[:2] for item in catalogue(q,r[1],f,W)[1]])
~~~

The chart distances are W[i] evaluated at the unique root of f in the bracket. M[i] is the corresponding original class. Divide by the coordinate for original class 0 to recover the original normalization. With K the six (primitive ascending coefficient tuple, Thom sign string) pairs, the full portable ID is (word,K). The last ratio is 1. portable.jsonl stores the additional results and uses orbit indices, instead of keep bits, only internally in catalogue(). Duplicate spectra and duplicate rank words are both real hazards. Using the rank word alone loses 40 of the 4,145 classes. Treating the two assignments of 001123045420601 as the same spectrum loses a class. The seven tests include a tampered proof, a colliding assignment, an exact zero, close nonzero values, and a collinear example.

## Regenerate or scale out

Search uses GNU C++17 (tested g++ 14.2.0) and GMP development headers. reduce.cpp adapts the earlier pilot's m5/decomp18/basis.cpp. algebra.py uses the pilot's Krylov idea with a new recipe replay. The C++ program is only a search aid.

~~~sh
g++ -O3 -std=c++17 reduce.cpp -lgmpxx -lgmp -o search
python generate.py sample.txt 8 > initial
python retry.py initial > fresh
python check.py --proof fresh -j 8 > fresh-results
~~~

Retries may pick a different chart and change root indices. The archived summary compares exact indices with the original proof, so compare fresh runs via portable IDs or release bijections instead. For a full run the following makes 128 deterministic shards. Production is not scheduled. The create step alone was also tested with 16 shards (504,483 keys and 1,649,012 rows). Example commands for one shard follow.

~~~sh
python shards.py create campaign 128 /path/to/rigid6_7.txt.gz
d=campaign/000
python generate.py "$d/keys" 8 > "$d/initial"
python retry.py "$d/initial" > "$d/proof"
python check.py --keys "$d/keys" --proof "$d/proof" --release "$d/rows" -j 8 > "$d/verified"
~~~

Run the last three commands for each distinct shard directory, then run the following. Preserve the inputs and the generated proof and verification files separately for review. Use small batches on preemptible hosts. The generator writes one complete line per key as it finishes and does not resume automatically.

~~~sh
python shards.py audit campaign 128
~~~

The audit checks manifest coverage and consistency of completed logs. It does not re-execute the checker. Regenerate check logs from the proofs against freshly extracted rows for independent review. Any null, exception, non-bijection or disagreement must be investigated. Inspect rank-zero transverse matrices separately. Diagnose a missing relation by changing chart or separating form, increasing the bound or computing a saturated component decomposition. Never classify a capped case by its release status.

## Timing and limits

Search CPU includes child usage and failed attempts. The first eight-worker search took 410.85 seconds elapsed, before a single extra retry on 000121302425650. Its first four timeouts used 43.7085 CPU seconds and seed 614 succeeded with 0.6846 more. The original check ran in four partially overlapping batches of 800, 224, 156 and 100 records using 5, 3, 3 and 6 workers. A clean eight-worker check of all proofs took 108.31 seconds. second.jsonl and second-summary.txt record that second pass. Its mathematical output agreed exactly. Each estimate uses the same search and one replay. Do not add the two estimates. Overlap, load, time limits and virtual CPU frequency affect timing. The projected 293 to 331 core-hours exclude optional portable keys, startup, scheduling, human review, the separate pilot groups and unknown exceptions. The estimates cover the two populations before deducting this sample. The 503,203 other patterns have not been certified here. A first-order storage estimate for raw proof records is about 246 MB, excluding the release, replay results and logs.

The trust base includes Python, FLINT's exact arithmetic, and the supplied reduction, sign and group logic. Numerical complex isolators serve only as proposals. The clean replay is a second execution of the same Python checker, not a formally verified proof or an independent CAS implementation. An external release row certifies no algebraic identity. It is compared at the stated decimal precision only.
