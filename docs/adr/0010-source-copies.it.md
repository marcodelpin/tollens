[English](0010-source-copies.md) | **Italiano**

# ADR 0010 - Quale copia di una fonte è stata letta

- Stato: accettato
- Data: 2026-12-25
- Ambito: `tools/quotes.py`, `tools/source-copies.tsv`, regola 2.11 della guida al metodo

## Contesto

Il registro delle citazioni conservava, per ogni citazione, un'impronta delle parole, l'esito della ricerca nella
fonte e la data. Non diceva quale copia della fonte era stata letta. Se una lettura successiva dava un altro esito
per la stessa citazione, niente diceva se era cambiata la fonte o la nostra lettura. Lo ha segnalato Fabio Rovai,
che cura Open Ontologies, dopo aver letto il codice
([discussione 523 di quel progetto](https://github.com/fabio-rovai/open-ontologies/issues/523)), proponendo
un'impronta della copia accanto alla data.

## Decisione

1. La copia si registra una volta per ogni indirizzo, in un file a parte, `tools/source-copies.tsv`, e non su ogni
   riga del registro: molte citazioni hanno la stessa fonte, e una fonte si può rileggere senza toccarle.
2. L'impronta è del testo ricavato dal file scaricato, non del file. Menu, script e date di una pagina web cambiano
   a ogni visita mentre il testo resta lo stesso.
3. Il testo dipende dal codice che lo ricava, quindi la riga porta anche la versione di quel codice. Una prova
   automatica tiene ferma la versione: se il testo ricavato da due campioni cambia, fallisce finché la versione non sale.
4. La riga dice dove il testo è stato letto, quando non è l'indirizzo stesso: il file di testo accanto a una
   scansione, o una pagina archiviata.
5. Quando una citazione non è più come registrata, `--fetch` dice se la fonte è cambiata rispetto alla copia
   registrata, o se la copia è la stessa: in quel caso il cambiamento è nostro.
6. Una copia cambiata si registra solo quando ogni citazione trovata in essa è ancora come dice il registro. Fino ad
   allora resta la riga vecchia, perché nomina la copia su cui il registro è stato controllato.
7. Senza rete, `verify.sh` fallisce quando una fonte in cui sono state trovate citazioni non ha una copia registrata.

## Conseguenze

- MEASURED_IT
- Il testo di una fonte non viene conservato: l'impronta dice che un testo è cambiato, non che cosa è cambiato.
- Le copie registrate il 25 dicembre 2026 sono le prime. Per le ricerche del 22 dicembre non si sa quale copia fu
  letta; sono state rifatte, con gli stessi esiti.
