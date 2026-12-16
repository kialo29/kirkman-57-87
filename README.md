# Large sets of Kirkman triple systems of orders 57 and 87

[Read the paper](Kirkman-57-and-87.pdf) · [Inspect the short Python check](check.py) · [Read the Lean proof](Kirkman.lean)

**Request for review · 16 December 2026**

Does anyone know of earlier constructions of LKTS(57) or LKTS(87), including results that imply either case indirectly? References, independent checks and comments on the construction are welcome in the discussion where this was shared or in a GitHub issue.

Chen Wang’s [July 2026 preprint, §4, p. 11](https://arxiv.org/pdf/2607.21521#page=11) identifies 57 and 87 as the two smallest outstanding cases and the only remaining gaps below 200. This repository gives explicit constructions for both orders. The general existence problem remains open. No claim of priority or peer review is made.

**AI disclosure.** OpenAI Codex generated the constructions, search code, research note and Lean proof in response to a user request. A separate ChatGPT session rebuilt the proof and tested the schedules. These are computational checks. Human review is welcome.

## What the tables show

A day splits everyone into groups of three. In a schedule, each pair meets exactly once. Across all schedules for the same order, each possible trio appears exactly once.

| People | Schedules | Days per schedule | Groups per day | Trios overall |
| ---: | ---: | ---: | ---: | ---: |
| [57](starter57.txt) | 55 | 28 | 19 | 29,260 |
| [87](starter87.txt) | 85 | 43 | 29 | 105,995 |

One starting schedule generates each collection. For v people, add the same shift to every label below v − 2, wrapping around modulo v − 2. The last two labels stay fixed. Use every shift from 0 to v − 3.

For example, the first day for 57 people contains the trio {0, 1, 54}. Adding one produces {1, 2, 0}. The trio {0, 55, 56} on the last day becomes {1, 55, 56}.

## How to check the result

- **On paper.** Pages 1–2 state the result and give a proof using offsets between labels. Pages 3–5 explain the search, including the obstruction to reflection symmetry at 87. Page 6 gives a direct counting test. Pages 7–11 print every starting day.
- **With Python.** [check.py](check.py) contains the entire counting test and both tables. Only the Python standard library is needed. Read the first 30 lines to see what it counts, then run the file with Python 3.9 or later.
- **With Lean.** [Kirkman.lean](Kirkman.lean) imports only the standard library. The definitions `IsKTS` and `IsLKTS` near the top specify the incidences. The final theorem `Kirkman.two_cyclic_constructions` proves both cases. Use Lean 4.37.0.
- **To reproduce the search.** The [original archive](Kirkman-57-and-87.zip) includes all Python and C++ sources, the starter files, verification logs and reproduction instructions.

```sh
python3 check.py
lean Kirkman.lean
```

The commands are independent. Neither requires running the search.
