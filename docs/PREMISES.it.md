[English](PREMISES.md) | **Italiano**

# Le premesse: necessarie, superflue, insieme

Generato da `tools/Ablation.lean`, non modificato a mano; ogni risposta è in `tools/ablation-report.tsv`. Che cosa significano le parole, e che cosa no, è in [ADR 0004](adr/0004-premise-ablation.it.md).

## Copertura

83 argomentazioni con un teorema citato come VALIDO o INCONSISTENTE, 206 citazioni di teoremi (15 senza premesse), 586 premesse. Una risposta, NEEDED o IDLE, è stata raggiunta per 365 premesse; per 49 non è stata trovata, 172 sono fuori portata.

## Conteggi

Le prime quattro colonne contano le premesse, le altre quattro i teoremi.

| tema | NEEDED | IDLE | UNKNOWN | OUT OF REACH | TOGETHER | CONTRADICTORY | UNKNOWN | OUT OF REACH |
|---|---|---|---|---|---|---|---|---|
| classics | 241 | 2 | 49 | 78 | 56 | 38 | 4 | 27 |
| social-choice | 0 | 0 | 0 | 13 | 0 | 1 | 0 | 1 |
| vagueness | 6 | 1 | 0 | 43 | 5 | 11 | 0 | 5 |
| free-will | 29 | 0 | 0 | 0 | 8 | 1 | 0 | 0 |
| is-ought | 17 | 0 | 0 | 5 | 3 | 1 | 0 | 2 |
| personal-identity | 28 | 0 | 0 | 11 | 4 | 2 | 0 | 4 |
| knowledge | 11 | 1 | 0 | 17 | 2 | 2 | 0 | 5 |
| calculation | 29 | 0 | 0 | 5 | 6 | 2 | 0 | 1 |
| totale | 361 | 4 | 49 | 172 | 84 | 58 | 4 | 45 |

## VALIDO, e le premesse si contraddicono

Ciascuno va letto. Un teorema sull'esplosione, o una confutazione enunciata come "le premesse implicano il falso", è inteso così; ogni altro sarebbe un VALIDO vuoto.

- A0058, `Classics.Hegel.explosion_classical`
- A0058, `Classics.Hegel.lp_explodes_without_gluts`
- A0081, `Classics.Wittgenstein.turing_explosion`
- A0082, `Classics.Wittgenstein.classical_where_consistent`
- A0112, `Vagueness.Epistemic.V3_cutoff_unknowable`

## Premesse superflue

La conclusione è stata dimostrata senza la premessa, tenendo le altre, in logica classica.

- A0041, `Classics.Spinoza.spinoza_p11`: `a7`
- A0065, `Classics.Intuitionism.exists_of_decided_lean`: `decided`
- A0118, `Vagueness.Gradualism.V9_gradualism_as_degrees`: `scale`
- A0156, `Knowledge.Classics.KN1_with_uniformity`: `untried`
