[English](0006-two-repositories.md) | **Italiano**

# ADR 0006 - Due repository: il motore con i suoi esempi, e i dibattiti

- Stato: accettata
- Data: 2026-12-23
- Ambito: `topics.tsv`, `repo.tsv`, `ids-elsewhere.tsv`, `tools/`, `verify.sh`, `MOVED.it.md`
- Precisa: [ADR 0002](0002-verifier-scope.it.md)

## Contesto

Un solo repository conteneva due cose: un modo di verificare le argomentazioni (il nucleo Lean, i controlli, la
guida al metodo) e 161 argomentazioni in quattordici temi. Sei di quei temi sono questioni pubbliche
controverse. Chi voleva il metodo doveva prendere anche i dibattiti, e chi voleva verificare argomentazioni
proprie doveva copiare gli strumenti, perché i nomi dei temi erano scritti al loro interno.

## Decisione

1. **Tollens conserva il motore e otto temi** (98 righe): classici, scelta sociale, vaghezza, libero arbitrio,
   essere e dover essere, identità personale, conoscenza, il dibattito sul calcolo. Mostrano il metodo su
   argomentazioni di tipo diverso.
2. **I sei dibattiti sono in [tollens-debates](https://github.com/marcodelpin/tollens-debates)** (63 righe): aborto, economia, fine vita, sentenze,
   etica animale, editoriali. La divisione non dice nulla sul valore di un tema, e nessun verdetto è cambiato.
3. **Il motore è una sola dipendenza Lake.** Lake scarica l'intero Tollens in `.lake/packages/tollens/`, così un
   solo commit fissato porta sia `Proofs/Core/` sia gli strumenti. Nulla è copiato.
4. **Nessuno strumento nomina un tema.** I temi sono righe di `topics.tsv`; gli strumenti lo leggono dal
   repository che si verifica, che può essere diverso da quello che li contiene. Una cartella di snippet senza
   riga fa fallire il controllo.
5. **La seconda libreria ha un altro nome**, `Debates`. Con due librerie di nome `Proofs`, Lake cerca i moduli
   dell'una dentro l'altra e la compilazione fallisce. I nomi dei teoremi non sono cambiati.
6. **Una numerazione, due registri.** Nessun id è cambiato. Gli id nuovi stanno sotto 5000 in Tollens e da 5000
   in su in tollens-debates. Ogni repository legge il registro dell'altro: qui `ids-elsewhere.tsv`, là
   l'`ids.tsv` del motore fissato. Un id presente in entrambi è un errore.

## Alternative scartate

- **Un submodule git**: un secondo riferimento fissato accanto a quello che Lake richiede per l'import; i due
  possono essere in disaccordo.
- **Una copia rilasciata degli strumenti**: una correzione in una copia non arriva all'altra.
- **Una azione CI condivisa**: funziona solo su un server, mentre `verify.sh` deve girare sulla macchina di chi
  legge.
- **Cartelle che rimandano al nuovo indirizzo**: `MOVED.it.md` lo dice una volta sola.

## Limiti

- Tre funzioni del motore non hanno qui un tema che le usi: la tabella delle posizioni, la pagina degli
  ordinamenti giuridici, le coppie di una tesi e della risposta pubblicata. Qui le provano solo i test unitari.
- Il commit fissato cambia solo quando qualcuno lo modifica. A ogni push la CI di questo repository compila e verifica
  anche tollens-debates con il motore modificato, così una modifica che lo rompe si vede prima qui.
- Una terza raccolta deve scegliere il proprio blocco di id: nulla impedisce uno scontro con un repository che
  il registro non nomina.
- Una modifica al testo delle pagine generate fa fallire questo job finché tollens-debates non le riscrive.

## Conseguenze

Il vecchio indirizzo di un file spostato non si apre più sul ramo principale; `MOVED.it.md` dà quello nuovo, e il
tag `single-repository` conserva l'ultimo commit con tutto insieme. `docs/PREMISES.it.md` e `docs/SOURCES.it.md`
sono generati in ogni repository dalle proprie righe. La guida al metodo ha una sola copia, qui.
