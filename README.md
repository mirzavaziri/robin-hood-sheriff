# The Robin Hood and Sheriff game

Verification code for the paper *The Robin Hood and Sheriff game* by **Madjid Mirzavaziri** and **Daniel Yaqubi**
([paper page](https://mirzavaziri.arith.land/papers/robin-hood-sheriff/)).

Archived version: [doi:10.5281/zenodo.25633073](https://doi.org/10.5281/zenodo.25633073).

Two players take turns cutting a ruler of length `n` at integer marks until it lies in `k` pieces. The Sheriff
wants the sorted lengths to be unequal and Robin Hood wants them equal, both measured in the dominance order of
partitions. The paper shows that the Sheriff never loses by cutting off unit pieces, solves the game for `k <= 5`,
proves that for large `n` the answer is periodic in `n`, and finds frontiers that are not principal (for `k = 12`
infinitely many).

## What the script checks

`robin_hood_sheriff.py` solves the game exactly on partitions, with memoization and with all targets at once
(bitmasks), and prints `PASS` or `FAIL` for each claim against the value stated in the paper:

| claim | range checked |
|---|---|
| Theorem 3.2: restricting the Sheriff to shaves changes neither set | both games, `2 <= k <= 6`, `n <= 16` |
| Lemma 3.3: every partition Robin Hood can force has at least `s` ones | `k <= 10`, `n <= 24` |
| Theorem 3.4: the frontiers of the Sheriff-first game come from the Robin-first game with one piece less | `k <= 7`, `n <= 18` |
| Theorem 4.2: saddle value `v_k(n)` for `k <= 5`, including `v_5(6)`, `v_5(7)` | `n <= 40` |
| Corollary 4.3 and Example 4.4 (`k = 3`) | `n <= 22` and `n <= 40` |
| Lemma 5.1: Robin Hood keeps his parts in `[x-s, x+1]` | `k <= 9`, `n <= 45` |
| Table 1: frontiers of the offset game for `k <= 12`, every residue class | offsets bounded by `3L` and `4L`, results must agree |
| Theorem 6.1: in the offset game for `k = 12`, `j = 4`, Robin Hood forces `tau_A` and `tau_B` but not their meet `tau_M` | also with offsets up to `6L` |
| Remark 6.2: the `k = 10` offset claims, and no saddle value in the full game for `n = 31` | |
| Section 6: the frontier of `(17, 8)`, and that it is the smallest non-principal one | |
| Table 2: the non-principal frontiers, over the paper's search ranges, and the three-element frontier at `(39, 14)` | `k <= 10, n <= 30`; `k = 12, 24 <= n <= 34`; `k = 14, 30 <= n <= 40` |

The searches that are not themselves about the shaving theorem let the Sheriff only shave (Theorem 3.2);
the small cases are also solved with all splits for both players. The table of offset frontiers comes from a
search with bounded offsets, as in the paper; the script checks that it does not change when the bound grows.
At the end the script also prints, for information only, from which `n` (up to 30) the full game agrees with
the offset game.

## Running

```bash
python3 robin_hood_sheriff.py           # all checks, about 40 seconds
python3 robin_hood_sheriff.py --quick   # without the k = 14 rows and the n = 31 search
```

Python 3.8 or later, standard library only. The exit status is 0 exactly when every check passes. The output of a
full run is in `RESULTS.txt`.

## License

MIT. See `LICENSE`.
