[English](0003-quotation-ledger.md) | **Italiano**

# ADR 0003 - Che cosa accetta il controllo delle citazioni

- Stato: accettato
- Data: 2026-12-22
- Ambito: `tools/quotes.py`, `tools/quotes.tsv`, regola 2.11 della guida al metodo

## Contesto

La prima versione del controllo confrontava le parole di una citazione con la fonte e leggeva fino alla fine
della frase. Una revisione ha mostrato tre modi di superarlo in cui un autore attento può cadere per errore:
una citazione sbagliata con l'etichetta "translation" o "not a quotation" non veniva più guardata; una
citazione che comincia dopo "è falso che" o "se" passava; passavano parole trovate in una fonte diversa da
quella indicata.

## Decisione

1. "translation" (traduzione) è accettata solo in una pagina italiana, e il motivo deve indicare il testo inglese
   che viene reso, che deve esistere nella pagina inglese come citazione. "Not a quotation" (non è una citazione)
   richiede un motivo che nessun altro testo della pagina ha; in una pagina italiana il motivo può indicare il
   testo inglese, che deve avere la stessa etichetta.
2. La negazione o la condizione che nella frase precede una citazione è una colonna del registro, e richiede
   un motivo proprio.
3. La fonte di una riga è una di quelle indicate accanto alla citazione, oppure la riga dice perché non lo è.
4. `--fetch` cerca anche le parole dei testi con un'etichetta, e stampa quelli che trova. Non fallisce per
   questo: una parola come "vero" si trova in quasi ogni fonte, e solo un lettore distingue una menzione da
   una citazione.
5. I conteggi del README sono confrontati da un test con quelli dello strumento.

## Conseguenze

- Un nuovo testo tra virgolette doppie in una pagina coperta costa una riga del registro con il suo motivo.
- I motivi sono giudizi. Un motivo falso che nessun altro testo ha supera il controllo senza rete.
