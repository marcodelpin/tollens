**English** | [Italiano](MOVED.it.md)

# Moved - where the six debate topics are now

Six topics, 63 arguments, moved from this repository to [tollens-debates](https://github.com/marcodelpin/tollens-debates). The files kept their
names inside each folder, and no id changed.

| Topic | Old folder | New address | Old library folder | New library folder | Ids (rows) |
|---|---|---|---|---|---|
| Abortion | `abortion/` | [`abortion/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/abortion) | `Proofs/Abortion/` | [`Debates/Abortion/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Abortion) | A0001-A0027 (27) |
| Economics and politics | `economics/` | [`economics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/economics) | `Proofs/Economics/` | [`Debates/Economics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Economics) | A0087-A0099 (13) |
| End of life | `end-of-life/` | [`end-of-life/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/end-of-life) | `Proofs/EndOfLife/` | [`Debates/EndOfLife/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/EndOfLife) | A0119-A0123 (5) |
| Court rulings | `rulings/` | [`rulings/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/rulings) | `Proofs/Rulings/` | [`Debates/Rulings/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Rulings) | A0124-A0129 (6) |
| Animal ethics | `animal-ethics/` | [`animal-ethics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/animal-ethics) | `Proofs/AnimalEthics/` | [`Debates/AnimalEthics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/AnimalEthics) | A0136-A0142 (7) |
| Editorials | `editorials/` | [`editorials/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/editorials) | `Proofs/Editorials/` | [`Debates/Editorials/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Editorials) | A0143-A0147 (5) |

- **An old link to a file**: replace `marcodelpin/tollens` with `marcodelpin/tollens-debates` in the address,
  and `Proofs/` with `Debates/` for a library file.
- **The files as they were**: the tag [`single-repository`](https://github.com/marcodelpin/tollens/tree/single-repository) marks the last commit
  that held every topic. A commit address of that time still works.
- **An id**: `ids-elsewhere.tsv` lists the ids of the arguments and of the sources that moved;
  `python3 tools/ids.py resolve A0001` prints the new address.
- **A Lean name**: the theorems kept their names; only the module changed, for example
  `import Proofs.Abortion.Laws` is now `import Debates.Abortion.Laws`.

The reasons are in [ADR 0006](docs/adr/0006-two-repositories.md).
