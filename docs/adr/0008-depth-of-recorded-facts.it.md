[English](0008-depth-of-recorded-facts.md) | **Italiano**

# ADR 0008 - Un fatto registrato senza fonte lascia la riga a profondità 1

- Stato: accettata
- Data: 2026-12-23
- Ambito: `tools/depth.py`, le colonne `depth` e `status_note` di `ids.tsv`, la riga di stato della pagina di ogni tema
- Precisa: [ADR 0001](0001-verifier-contract.it.md), [ADR 0005](0005-sources-as-data.it.md)

## Contesto

La profondità 2 dice che ogni premessa ha una fonte, oppure è una definizione o una premessa morale dichiarata. Il programma
accettava una riga appena un punto della pagina del tema la nominava, e non guardava le premesse una per una. Dall'ADR 0005 ogni
premessa ha anche una scheda in `tools/premises.tsv`. Su sette righe le due cose non concordavano: la pagina contava la riga come
provvista di fonti, e la scheda diceva di una sua premessa "fatto senza fonte".

## Decisione

1. **Si legge anche la scheda.** In qualunque modo una riga soddisfi il secondo criterio, una premessa registrata come "fatto senza
   fonte" lo fa fallire. La nota in `ids.tsv` ne dà i nomi.
2. **Una condizione del caso, se dichiarata, non è un fatto di quel tipo.** Pone ciò di cui parla il teorema, e nessuno la sostiene. La
   dichiara l'etichetta: `[condition of the case]` quando nessun testo è nominato, `[fact, stipulated]` quando la pone un
   esempio di un testo.
3. **Altri due gruppi sono contati, e non cambiano nulla.** Sono le righe con una premessa ricostruita da noi e quelle con una premessa
   la cui fonte non è dichiarata, in entrambi i casi sotto un'etichetta diversa da definizione e premessa morale.
   `tools/depth.py derive` le stampa con i loro id.
4. **Un repository o un tema senza schede** è letto come prima.

## Conseguenze

- In Tollens nessuna profondità cambia. In tollens-debates tre righe passano da profondità 3 a 1: A0143, A0145 e A0146 (editoriali).
  Quattro righe del fine vita (A0119, A0120, A0122, A0123) restano a 2: una persona ne ha riletto i fatti e li ha etichettati
  come definizioni o condizioni del caso. Non cambia alcun teorema né alcun verdetto.
- Una profondità più bassa non dice nulla contro l'argomento: dice che la nostra analisi si ferma prima.
- Un'etichetta è un'affermazione sulla premessa, fatta da una persona che la rilegge, non un modo per alzare una profondità.

## Limiti

- Il programma crede all'etichetta. Un fatto etichettato come condizione del caso passa; solo chi legge può vedere che è fuori
  posto. L'unico controllo è che `[condition of the case]` non nomini alcun testo.
- Le righe di un tema che le schede non coprono (`sources` in `topics.tsv`) sono giudicate soltanto dalla pagina e dalle etichette.
- Le schede coprono solo i teoremi elencati in `tools/ablation.tsv`.
