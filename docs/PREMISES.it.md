[English](PREMISES.md) | **Italiano**

# Le premesse: necessarie, superflue, insieme

Generato da `tools/Ablation.lean`, non modificato a mano; ogni risposta è in `tools/ablation-report.tsv`. Che cosa significano le parole, e che cosa no, è in [ADR 0004](adr/0004-premise-ablation.it.md).

## Copertura

139 argomentazioni con un teorema citato come VALIDO o INCONSISTENTE, 304 citazioni di teoremi (21 senza premesse), 930 premesse. Una risposta, NEEDED o IDLE, è stata raggiunta per 683 premesse; per 52 non è stata trovata, 195 sono fuori portata.

## Conteggi

Le prime quattro colonne contano le premesse, le altre quattro i teoremi.

| tema | NEEDED | IDLE | UNKNOWN | OUT OF REACH | TOGETHER | CONTRADICTORY | UNKNOWN | OUT OF REACH |
|---|---|---|---|---|---|---|---|---|
| abortion | 99 | 0 | 0 | 15 | 7 | 28 | 0 | 0 |
| classics | 241 | 2 | 49 | 78 | 56 | 38 | 4 | 27 |
| economics | 28 | 0 | 3 | 6 | 12 | 0 | 0 | 1 |
| social-choice | 0 | 0 | 0 | 13 | 0 | 1 | 0 | 1 |
| vagueness | 6 | 1 | 0 | 43 | 5 | 11 | 0 | 5 |
| end-of-life | 66 | 1 | 0 | 0 | 8 | 6 | 0 | 0 |
| rulings | 26 | 5 | 0 | 0 | 4 | 2 | 0 | 0 |
| free-will | 29 | 0 | 0 | 0 | 8 | 1 | 0 | 0 |
| animal-ethics | 62 | 0 | 0 | 0 | 10 | 4 | 0 | 0 |
| editorials | 26 | 5 | 0 | 2 | 7 | 3 | 0 | 0 |
| is-ought | 17 | 0 | 0 | 5 | 3 | 1 | 0 | 2 |
| personal-identity | 28 | 0 | 0 | 11 | 4 | 2 | 0 | 4 |
| knowledge | 11 | 1 | 0 | 17 | 2 | 2 | 0 | 5 |
| calculation | 29 | 0 | 0 | 5 | 6 | 2 | 0 | 1 |
| totale | 668 | 15 | 52 | 195 | 132 | 101 | 4 | 46 |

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
- A0120, `EndOfLife.EL2_withdrawal_permitted`: `T1`
- A0124, `Rulings.Cappato.law219_step`: `(unnamed 6: Irreversible)`
- A0124, `Rulings.Cappato.law219_step`: `(unnamed 7: Intolerable)`
- A0126, `Rulings.Cappato.state_position`: `(unnamed 3: Irreversible)`
- A0126, `Rulings.Cappato.state_position`: `(unnamed 4: Intolerable)`
- A0126, `Rulings.Cappato.state_position`: `(unnamed 5: Sustained)`
- A0145, `Editorials.Sufficiency.N3_no_nuclear_needed`: `available`
- A0146, `Editorials.Demand.N4_nuclear_needed`: `demand`
- A0146, `Editorials.Demand.N4_nuclear_needed`: `solarShort`
- A0146, `Editorials.Demand.N4_nuclear_needed`: `solarInMix`
- A0147, `Editorials.Disagreement.N5_disputed_premises_decide`: `demand`
- A0156, `Knowledge.Classics.KN1_with_uniformity`: `untried`
