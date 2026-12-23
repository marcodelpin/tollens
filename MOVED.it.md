[English](MOVED.md) | **Italiano**

# Spostati - dove sono ora i sei temi dei dibattiti

Sei temi, 63 argomentazioni, sono passati da questo repository a [tollens-debates](https://github.com/marcodelpin/tollens-debates). I file hanno
conservato il loro nome dentro ogni cartella, e nessun id è cambiato.

| Tema | Vecchia cartella | Nuovo indirizzo | Vecchia cartella della libreria | Nuova cartella della libreria | Id (righe) |
|---|---|---|---|---|---|
| Aborto | `abortion/` | [`abortion/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/abortion) | `Proofs/Abortion/` | [`Debates/Abortion/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Abortion) | A0001-A0027 (27) |
| Economia e politica | `economics/` | [`economics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/economics) | `Proofs/Economics/` | [`Debates/Economics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Economics) | A0087-A0099 (13) |
| Fine vita | `end-of-life/` | [`end-of-life/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/end-of-life) | `Proofs/EndOfLife/` | [`Debates/EndOfLife/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/EndOfLife) | A0119-A0123 (5) |
| Sentenze | `rulings/` | [`rulings/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/rulings) | `Proofs/Rulings/` | [`Debates/Rulings/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Rulings) | A0124-A0129 (6) |
| Etica animale | `animal-ethics/` | [`animal-ethics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/animal-ethics) | `Proofs/AnimalEthics/` | [`Debates/AnimalEthics/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/AnimalEthics) | A0136-A0142 (7) |
| Editoriali | `editorials/` | [`editorials/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/editorials) | `Proofs/Editorials/` | [`Debates/Editorials/`](https://github.com/marcodelpin/tollens-debates/tree/HEAD/Debates/Editorials) | A0143-A0147 (5) |

- **Un vecchio link a un file**: nell'indirizzo si sostituisce `marcodelpin/tollens` con
  `marcodelpin/tollens-debates`, e `Proofs/` con `Debates/` per un file della libreria.
- **I file com'erano**: il tag [`single-repository`](https://github.com/marcodelpin/tollens/tree/single-repository) segna l'ultimo commit che
  conteneva tutti i temi. Un indirizzo che indica un commit di allora funziona ancora.
- **Un id**: `ids-elsewhere.tsv` elenca gli id delle argomentazioni e delle fonti che si sono spostate;
  `python3 tools/ids.py resolve A0001` stampa il nuovo indirizzo.
- **Un nome Lean**: i teoremi hanno conservato il loro nome; è cambiato solo il modulo, per esempio
  `import Proofs.Abortion.Laws` è ora `import Debates.Abortion.Laws`.

Le ragioni sono in [ADR 0006](docs/adr/0006-two-repositories.it.md).
