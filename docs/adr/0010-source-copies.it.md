[English](0010-source-copies.md) | **Italiano**

# ADR 0010 - Quale copia di una fonte è stata letta

- Stato: accettato
- Data: 2026-12-25
- Ambito: `tools/quotes.py`, `tools/source-copies.tsv`, regola 2.11 della guida al metodo

## Contesto

Il registro delle citazioni conservava, per ogni citazione, un'impronta delle parole, l'esito della ricerca nella
fonte e la data. Non diceva quale copia della fonte era stata letta. Se una lettura successiva dava un altro esito
per la stessa citazione, niente diceva se era cambiata la fonte o la nostra lettura. Fabio Rovai, che cura Open
Ontologies, ha letto il codice, [ha segnalato](https://github.com/fabio-rovai/open-ontologies/issues/523#issuecomment-8042189383)
che il registro aveva una data ma non la copia letta, e ha proposto un'impronta della copia scaricata. Noi prendiamo
l'impronta del testo che se ne ricava, una volta per ogni indirizzo, per le ragioni che seguono.

## Decisione

1. La copia si registra una volta per ogni indirizzo, in un file a parte, `tools/source-copies.tsv`, e non su ogni
   riga del registro: molte citazioni hanno la stessa fonte, e una fonte si può rileggere senza toccarle.
2. L'impronta è del testo ricavato dal file scaricato, non del file, il cui codice (script, stili, attributi) può
   cambiare a ogni visita con lo stesso testo. Ciò che vede chi legge la pagina conta come testo: una voce nuova nel
   menu o una data nuova in fondo alla pagina sono segnalate come un cambiamento della fonte.
3. Il testo dipende dal codice che lo ricava, quindi la riga porta anche la versione di quel codice. Una prova
   automatica fallisce quando cambia il testo ricavato dai suoi campioni, e chiede una versione nuova. Vede solo ciò
   che i campioni contengono: chi cambia quel codice alza la versione. Senza rete, una riga scritta da una versione
   precedente è un errore.
4. La riga dice dove il testo è stato letto, quando non è l'indirizzo stesso: il file di testo accanto a una
   scansione, o una pagina archiviata.
5. Quando una citazione non è più come registrata, `--fetch` dice che è cambiata la fonte, o che il cambiamento è
   nostro, o che non si può dire. È nostro solo quando ogni indirizzo della fonte nominata dal registro è stato letto
   quel giorno ed è la copia registrata.
6. Una copia cambiata si registra solo quando ogni citazione del registro in essa è stata cercata ed è come
   registrata. Fino ad allora resta la riga vecchia, perché nomina la copia su cui il registro è stato controllato.
   Una pagina archiviata non prende il posto di quella viva, e una pagina viva sostituisce quella archiviata.
7. Senza rete, `verify.sh` fallisce quando una fonte in cui sono state trovate citazioni non ha una copia registrata,
   anche se manca l'intero file.

## Conseguenze

- Misurato il 25 dicembre 2026, con tre letture in un quarto d'ora: il testo dei 16 indirizzi registrati era ogni
  volta lo stesso, mentre la pagina di uno di essi (econlib.org) era ogni volta un file diverso. Come si comportano le fonti
  nel corso dei mesi non si sa ancora.
- Il testo di una fonte non viene conservato: l'impronta dice che un testo è cambiato, non che cosa è cambiato. Senza
  rete niente può dire se un'impronta è giusta: serve un'altra lettura.
- Una fonte può avere più indirizzi, e il registro non dice in quale è stata trovata una citazione. Quando ne lascia
  uno e resta in un altro, è segnalato solo il cambiamento del primo.
- Le copie registrate il 25 dicembre 2026 sono le prime. Per le ricerche del 22 dicembre non si sa quale copia fu
  letta; sono state rifatte, con gli stessi esiti.
