[English](0005-sources-as-data.md) | **Italiano**

# ADR 0005 - Le fonti come dati: che cosa possono dire le schede delle premesse

- Stato: accettata
- Data: 2026-12-23
- Ambito: `tools/sources.py`, `tools/premises.tsv`, `tools/sources.tsv`, `docs/sources.json`, `docs/SOURCES.it.md`
- Precisa: [ADR 0002](0002-verifier-scope.it.md)

## Contesto

Il documento, il passo e la data dietro una premessa erano prosa: un'etichetta e l'id di una fonte in un commento
Lean, una riga sotto "Fonti" nella pagina. Un programma non poteva chiedere quali premesse poggiano su un
documento, né quali non ne hanno.

## Decisione

1. **Il commento è l'unico posto in cui scrive una persona.** `tools/premises.tsv` è ricavato dai commenti, con
   il testo di ciascuno, e il controllo confronta i due. Nessuno lo modifica a mano.
2. **Le premesse sono quelle che elenca Lean**, in `tools/ablation-report.tsv`. Anche una premessa senza
   commento ha una scheda, "non dichiarato". Una che sta nei tipi, come "la ricerca ha un primo stadio", è nota
   solo dal suo commento.
3. **Sette stati, secondo regole fisse**, scritte all'inizio di `tools/sources.py`. "Non dichiarato" non è mai
   un'ipotesi. Tre regole sono severe di proposito:
   - "premessa di X" accanto a un testo che X non ha scritto è *attribuita da una fonte a un'altra*;
   - una premessa le cui fonti non sono state lette, secondo `ids.tsv`, è *non dichiarato*;
   - un fatto che un testo asserisce senza darne la fonte è un *fatto senza fonte*; il testo resta nominato.
4. **Una premessa ricostruita non poggia sul documento che il suo commento nomina.** Le risposte la elencano a
   parte. Una premessa di cui è ricostruita solo una clausola conserva il suo stato, con il segno "in parte".
5. **Un documento è descritto con parole che il repository ha già.** Autore, titolo, data e tipo devono
   comparire in `ids.tsv` o nella riga della fonte in una pagina. Ciò che non è noto resta vuoto ed è contato. Un
   identificativo esterno (DOI, arXiv, ELI, ECLI, ISBN, cmddr) richiede il giorno in cui è stata aperta la scheda
   a cui rimanda.
6. **L'esportazione è JSON semplice, non JSON-LD.** Un vocabolario JSON-LD aggiungerebbe affermazioni che non
   facciamo: per esempio che una premessa è "sostenuta da" un documento. Inoltre la libreria standard non può
   verificare che un contesto si espanda come previsto. Un programma che ha bisogno di RDF può convertire da sé
   le poche chiavi.

## Limiti

- Le schede dicono ciò che dicono i commenti. Non vedono un commento che legge male la sua fonte.
- Il passo è ciò che sta accanto all'id, fra le sue parentesi. Gli altri luoghi nominati in un commento restano
  nel suo testo.
- "Address" è il primo indirizzo dato per una fonte; un'opera in più volumi ne ha altri nella sua pagina.
- Il registro conteneva 199 fonti a questa data, prima della divisione di [ADR 0006](0006-two-repositories.it.md), molte note solo per l'indirizzo: lì autore, titolo e data sono vuoti.
- L'autore in "premessa di X" è cercato nelle parole di `ids.tsv` prima della prima virgola.
- Il controllo vede la forma di un identificativo esterno, non se indica quel documento.
- A questa data erano coperti otto temi. I commenti degli altri non seguono una forma unica, oppure non hanno id di fonti.

## Conseguenze

Un commento modificato richiede `python3 tools/sources.py --write`, e la differenza si legge prima del commit. Una
fonte nuova richiede la sua riga in `ids.tsv`; `--write` ne aggiunge la scheda. Un tema si copre scrivendo
`yes` nella sua colonna `sources` di `topics.tsv`.
