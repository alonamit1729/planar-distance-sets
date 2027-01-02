# Credits

* Price's library [erdos-89](https://github.com/Leeham06972452/erdos-89/tree/67b7fdf2b2a0d928684fc9c16f3d07635a594814)
  (commit `67b7fdf`) is Liam Price's repository. Its README credits Liam Price with direction and maintenance,
  GPT-6.3 Astra with the result and the preparation of the manuscript, and OpenAI Codex with continuing and
  completing the Lean formalization and its verification files. It is licensed under the Apache License 2.0
  ([`LICENSE-erdos-89`](LICENSE-erdos-89)).
* In part 1 of the patch, the changes to seven files were written by ChatGPT (GPT-6.3 Astra) for Alon Amit's
  PriceC48 campaign on 1 January 2027, and Claude wrote the two repairs of the eighth file, `EnergyFloor.lean`,
  without which the library did not build. Astra accepted both repairs as final and released the eight-file
  patch on 2 January 2027. The comments in `EnergyFloor.lean` that call the repairs a local diagnostic fix are
  kept, so that the released patch is reproduced exactly.
* Part 2 of the patch (Assertions A and B at every ratio bound, including the stronger passing bound with which
  `LargeDiscriminant.color_box` meets the budget of distances of part 1) and the files of `PriceKBridge/` were
  written by Claude for this project. Astra approved the change to `color_box` on 2 January 2027.
* `PriceCBridge/BridgeC.lean` was written by ChatGPT (GPT-6.3 Astra) for Alon Amit on 2 January 2027. It adapts
  the conversion of fields in `PriceKBridge/Common.lean` to Goel's definitions, and its author offers it under
  the Apache License 2.0.
* The four files of `PlanarDistinctDistances/Defs/` are Dave Goel's, unchanged, from commit
  [`2c968b4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/2c968b4cda0b42ab68978cc5e1605f540eda6145/lean/PlanarDistinctDistances/Defs)
  of his repository. His license and notice are in [`goel-licenses/`](goel-licenses).
* The scripts, the comparison files and this folder's README were written by Claude for this project.
* The port of the extended library to Lean 4.37.1 ([`../every-ratio-4.37.1/`](../every-ratio-4.37.1)), which
  changes 19 files for the newer Mathlib, and the library `PriceLibrary` of our Lean project
  ([`../../lean/PriceLibrary/`](../../lean/PriceLibrary)), apart from its unchanged copy of `BridgeC.lean`, were
  written by Claude for this project on 2 January 2027.
