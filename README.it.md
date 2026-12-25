[English](README.md) | **Italiano**

<p align="center"><img src="assets/tollens-512.png" alt="Tollens logo" width="160"></p>

# Tollens

Tollens verifica argomentazioni con un assistente di dimostrazione. Ogni argomentazione è scritta in
Lean 4 come un insieme di premesse dichiarate e una conclusione, e Lean verifica se la conclusione ne
segue. Il nome viene dal modus tollens, la regola "se P allora Q; non Q; dunque non P": quando una
conclusione viene respinta, almeno una delle premesse che la implicano deve cadere, e una
dimostrazione formale mostra esattamente quali sono quelle premesse.

Questo repository contiene il motore (il nucleo Lean in `Proofs/Core/`, i controlli in `tools/` e
`verify.sh`), la [guida al metodo](docs/METHOD.it.md) e otto temi con 98 argomentazioni verificate, dai
classici della filosofia al dibattito sul calcolo socialista. I dibattiti pubblici controversi sono in un
secondo repository, [tollens-debates](https://github.com/marcodelpin/tollens-debates): aborto, economia, etica animale, sentenze, fine vita ed
editoriali opposti, 63 argomentazioni, verificate da questo stesso motore. Il tag
[`single-repository`](https://github.com/marcodelpin/tollens/tree/single-repository) segna l'ultimo
commit con tutte e 161 in un solo posto; [`MOVED.it.md`](MOVED.it.md) dà il nuovo indirizzo di ogni
cartella. Per verificare le proprie argomentazioni con il motore, vedere
[Una raccolta propria](#una-raccolta-propria).

> **Stato e livello di validazione.** Scritto con l'assistenza dell'IA. Che cosa è verificato da
> una macchina: ogni teorema compila senza alcun `sorry`, e `verify.sh` ricontrolla ogni riga (98
> snippet autonomi compilano, 98 controlli negativi vengono respinti per la ragione prevista). Che
> cosa NON è verificato da una macchina: se una premessa è vera, se una formalizzazione è una lettura
> fedele della sua fonte, se una citazione è esatta (su quattro temi le
> parole di 256 citazioni sono state trovate nelle fonti; vedi Limiti). Il lavoro non è
> stato sottoposto a revisione paritaria. Uso previsto: materiale di consultazione e di ricerca,
> aperto alla revisione; per segnalare un errore indicare il file, l'id della riga e la premessa.

## Metodo

Il procedimento per analizzare un testo con Tollens (raccogliere, mappare, formalizzare, presentare
e rivedere) è nella guida al metodo, [`docs/METHOD.it.md`](docs/METHOD.it.md), raffinata nel tempo.

- **Lean decide la forma, mai la verità.** Lean 4 (solo il nucleo per ogni dimostrazione; nessun
  import di Mathlib) verifica che una conclusione segua dalle sue premesse, che un controesempio
  soddisfi le sue premesse, o che un insieme di affermazioni sia contraddittorio. Non dice nulla
  sulla verità di una premessa.
- **Le premesse sono dichiarate.** Ogni premessa è un'ipotesi nell'enunciato di un teorema, con un
  commento di una riga che dice che cosa significa. Nulla è nascosto in una definizione o in un
  assioma: una dichiarazione `axiom` nella libreria, in uno snippet
  o in un controllo fa fallire la verifica, e i soli assiomi che una
  dimostrazione può usare sono quelli standard di Lean, `propext`, `Quot.sound` e `Classical.choice`.
- **Le premesse sono classificate.** Le premesse sono etichettate per tipo nei commenti Lean
  (`[definition]`, `[fact]`, `[moral premise]`; un argomento può usare etichette proprie); una riga
  arriva alla profondità 2 quando la pagina del suo argomento elenca le sue premesse con le fonti,
  oppure quando ogni premessa `[fact]` ha una fonte sulla sua riga di etichetta (vedere Limiti), e
  la nota di stato di una riga sotto la profondità 2 (`ids.tsv`) nomina una premessa ancora senza
  etichetta o senza fonte; le letture interpretative di un testo sono nominate nel teorema che ne ha
  bisogno; le disposizioni normative riportano un grado di verifica nella pagina degli
  ordinamenti giuridici di [tollens-debates](https://github.com/marcodelpin/tollens-debates) (lette
  alla fonte primaria oppure no).
- **Un giudizio di valore è una premessa come tutte le altre.** I principi morali o politici non
  vengono fatti passare di contrabbando come fatti né vengono esclusi: compaiono come ipotesi con un
  nome, così un lettore che respinge una conclusione può indicare il principio che respinge.
- **Ogni riga ha un controllo negativo.** Per ogni verdetto, un file di controllo rimuove una
  premessa (oppure afferma la forma opposta, o aggiunge una premessa che il modello viola) e deve
  fallire la compilazione per una ragione di dimostrazione, non per un errore di battitura. Un
  controllo `proof-only` (`tools/controls.tsv`, colonna `claim`) mostra che la dimostrazione
  pubblicata dipende da ciò che il controllo cambia (la premessa che toglie, o la forma che rovescia
  dove il teorema enuncia un fatto calcolato e non ha premesse), non che una premessa sia
  necessaria; un controllo `model:` mostra una proprietà del modello o contromodello che nomina, e
  può non togliere alcuna premessa. La necessità è affermata solo dove è indicata una tale
  dichiarazione.

## Tipi di verdetto

| Verdetto | Significato | Che cosa produce Lean |
|---|---|---|
| VALID | la conclusione segue dalle premesse | una dimostrazione |
| INVALID | le premesse possono valere mentre la conclusione è falsa | un controesempio |
| INCONSISTENT | le affermazioni, prese insieme, implicano il falso | una dimostrazione del falso a partire da esse |
| CONSISTENT | le affermazioni possono valere tutte insieme | un modello di tutte |
| CONDITIONAL | le premesse nominate implicano il falso; non viene fornito alcun modello della posizione intera | una dimostrazione del falso a partire dalle premesse nominate |

Un verdetto CONSISTENT non dice nulla sulla verità delle affermazioni; un verdetto INCONSISTENT mostra
che un'affermazione deve cadere, non quale. La tabella degli ordinamenti giuridici di
tollens-debates usa livelli più fini, definiti lì. Il vocabolario è definito una sola volta, come forme di
enunciato, in `Proofs/Core/Verdicts.lean`.

INVALID si dice di premesse e di una conclusione, non di un autore. [`docs/STEPS.it.md`](docs/STEPS.it.md) dice
di chi è il passo: uno che il testo compie, uno di cui è il testo stesso a dire che non segue, o una forma
nostra.

### Profondità e revisione

Un verdetto dice che cosa segue; due misure ulteriori dicono fin dove arriva l'analisi di una riga e
chi l'ha controllata. **Profondità**, su una scala fissa in cui ogni livello comprende i precedenti:
1 la tesi è formalizzata; 2 ogni premessa ha una fonte o è una definizione o una premessa morale
dichiarata; 3 obiezioni e risposte sono formalizzate, come righe o teoremi; 4 il verdetto è
calibrato su un risultato formale pubblicato. **Revisione**: verificata dalla macchina (solo Lean),
umana (fedeltà alle fonti controllata da una persona), paritaria (peer review); nessuna riga è
ancora stata rivista da una persona. Sono colonne di `ids.tsv`, ricavate da `tools/depth.py` da ciò
che i file dichiarano, mai assegnate a mano: un livello che i file non permettono di stabilire conta
come non raggiunto, e la colonna `status_note` dice che cosa manca. Un criterio di profondità conta
solo quando i file ne nominano la prova: una fonte sulla riga stessa della premessa, un'obiezione o
una replica che è una riga o un teorema il cui commento lo dichiara, una taratura che nomina il
risultato formale pubblicato e ne afferma l'accordo; un confronto che la pagina chiama informale non
è una taratura. Un valore di revisione diverso da verificata dalla macchina richiede una riga di
prova in `tools/reviews.tsv`. Ogni pagina di argomento si apre
con una riga di stato generata da queste colonne. Una terza misura, l'ampiezza (quanta parte di un
argomento è coperta, rispetto a una mappa pubblica dei suoi argomenti), seguirà; fino ad allora ogni
pagina dice "ampiezza: non ancora misurata".

## Domini

- **Argomentazioni classiche della filosofia** - `classics/README.md` (A0028-A0086, `Proofs/Classics/`).
  Calibrazione rispetto a verdetti formali pubblicati (l'argomento ontologico di Gödel, il paradosso
  di Condorcet, Anselmo e Gaunilone, e altri), dove Lean deve riprodurre il risultato noto, più nuovo
  lavoro formale su argomentazioni per le quali non è stata trovata alcuna versione verificata a
  macchina.
- **Scelta sociale** - `social-choice/README.md` (A0100-A0109, `Proofs/SocialChoice/`). Il teorema di
  impossibilità di Arrow per 2 votanti e 3 alternative, calibrato sulla dimostrazione Isabelle/HOL
  pubblicata (Nipkow), con una regola concreta per ogni premessa tranne l'asimmetria che mostra le
  altre consistenti insieme (per l'asimmetria una regola simile non è data); collegato al paradosso
  di Condorcet (A0030).
- **Vaghezza** - `vagueness/README.md` (A0110-A0118, `Proofs/Vagueness/`). Il paradosso del sorite:
  l'insieme classico di premesse (inconsistente) e le risposte principali (epistemicismo,
  supervalutazionismo, gradi di verità, contestualismo, nichilismo) come insiemi alternativi di
  premesse, calibrati su una trattazione formale pubblicata e collegati alle righe sul gradualismo
  del dominio dell'aborto (in tollens-debates).
- **Libero arbitrio** - `free-will/README.md` (A0130-A0135, `Proofs/FreeWill/`). L'argomento della conseguenza di van Inwagen (regole Alpha e Beta), il contromodello pubblicato a Beta (McKay e Johnson) come modello Lean, la riparazione con Beta 2 e due repliche compatibiliste (il miracolo locale di Lewis; l'analisi condizionale con l'obiezione di Lehrer).
- **Essere e dover essere** - `is-ought/README.md` (A0149-A0151, `Proofs/IsOught/`). Il paragrafo di Hume su "è" e "deve" (Treatise 3.1.1): il passaggio dai soli fatti e quello con la premessa ponte dichiarata, la replica di Reid sui primi principi della morale, e il teorema di barriera di Restall e Russell con gli enunciati misti che non copre.
- **Identità personale** - `personal-identity/README.md` (A0153-A0155, `Proofs/PersonalIdentity/`). Il criterio di Locke, la stessa persona per la stessa coscienza (Essay II.xxvii), con il valoroso ufficiale di Reid; l'emendamento di Grice con i ricordi sovrapposti e ciò che non dice più; la stessa persona e lo stesso uomo in Locke. Il circolo di Butler è dato in parole.
- **Che cosa possiamo sapere** - `knowledge/README.md` (A0156-A0159, `Proofs/Knowledge/`). Hume sull'induzione: il passo dai casi osservati a quelli non osservati con e senza l'uniformità, il suo argomento per cui nulla prova l'uniformità, e la risposta di Reichenbach; il circolo cartesiano: l'obiezione di Arnauld e la risposta di Descartes sulla percezione presente e ricordata, con ciò che ogni sua lettura lascia da pagare.
- **Il dibattito sul calcolo socialista** - `calculation/README.md` (A0160-A0163, `Proofs/Calculation/`). Mises sul calcolo senza un mercato dei mezzi di produzione, e il limite che egli stesso gli pone; Hayek nel 1945 sulla conoscenza che non può essere data a una sola mente, e che cosa serve per estendere il suo argomento a un ufficio che fissa i prezzi; la risposta di Lange a Mises sui due sensi di prezzo; i tentativi ed errori di Taylor e Lange, con un valore giusto che resta fermo e uno che si sposta ([mappa](calculation/MAP.it.md)).
- **Fondamenti comuni** - `foundations/README.md` (`Proofs/Core/`). I concetti che più argomentazioni
  usano (verdetti, logica modale, nozioni deontiche), definiti una sola volta.

## Ambito e direzione

I domini qui sopra sono esempi svolti, scelti per mettere alla prova il metodo su argomentazioni di tipo
diverso: la filosofia, con verdetti formali pubblicati rispetto ai quali calibrarsi, teoremi di
impossibilità e paradossi, e un dibattito storico fra economisti con le repliche delle due parti. I
dibattiti pubblici controversi, dove il metodo incontra premesse empiriche, testi di legge, una pronuncia
giudiziaria ed editoriali di giornale, sono in [tollens-debates](https://github.com/marcodelpin/tollens-debates). Nessuno dei due elenchi è il
confine del progetto, che crescerà nel tempo. Direzioni allo studio:

- **Altre sentenze e altri articoli** - altre pronunce e altri commenti, nella forma che i temi di
  tollens-debates già usano.
- **Discussioni in generale** - qualunque scambio in cui le persone danno ragioni a sostegno di una
  conclusione, così che un disaccordo possa essere ricondotto alla premessa in cui le parti si
  separano.

Il metodo resta lo stesso: premesse dichiarate, verdetti verificati a macchina, un controllo negativo
per ogni riga.

## Lavori affini

I progetti vicini a Tollens (ontologie con certificati verificati, filosofia in Lean, mappe di
argomenti, strumenti di verifica, diritto e scelta sociale), il giorno in cui li abbiamo letti e, funzione
per funzione, che cosa fanno loro e che cosa fa Tollens: [`docs/RELATED-WORK.it.md`](docs/RELATED-WORK.it.md).

## Come verificare

Tutto può essere ricontrollato senza fidarsi di questo testo. Per ogni riga il repository contiene,
nella directory `<topic>` del suo dominio (`classics/`, `social-choice/`, `vagueness/`,
`free-will/`, `is-ought/`, `personal-identity/`, `knowledge/`, `calculation/`; l'elenco è `topics.tsv`):

- `<topic>/snippets/<id>.lean` - un file Lean autonomo (solo il nucleo, nessun import) con le
  dichiarazioni che la riga cita, copiate senza modifiche da `Proofs/` (con incorporate le
  definizioni di `Proofs/Core/` che usano), e una riga di commento per ogni premessa che dice che cosa
  significa;
- `<topic>/controls/<id>_control.lean` - il controllo negativo descritto sopra. Prima del primo
  marcatore `-- CONTROL` ogni file di controllo contiene teoremi "gemelli" con TUTTE le loro premesse e
  la stessa dimostrazione generica: devono compilare, il che mostra che il metodo di dimostrazione non
  è la ragione del fallimento.

```
git clone https://github.com/marcodelpin/tollens.git && cd tollens
lake build                          # the whole library (needed by the copy check of verify.sh)
bash verify.sh                      # every row: snippets, controls, axioms, copies
lake env lean $(python3 tools/lean_entry.py Ablation)   # is each premise needed, can they stand together (docs/PREMISES.it.md)
lake env lean $(python3 tools/lean_entry.py SameForm)   # have two premises that a map counts as one the same form (docs/adr/0007-debate-map.it.md)
python3 tools/sources.py on F0197    # which premises rest on this document (docs/SOURCES.it.md)
python3 tools/map.py states           # premises set aside: how many cases are answered, how many NOT STUDIED (docs/adr/0007-debate-map.it.md)
lean classics/snippets/A0045.lean   # one row
```

`verify.sh` stampa una riga per ogni riga della tabella, per esempio
`A0045 snippet=OK control=REJECTED axioms=Classical.choice,propext`, chiude ciascuna delle sue otto
tabelle (argomentazioni classiche, scelta sociale, vaghezza, libero arbitrio, essere e dover essere,
identità personale, che cosa possiamo sapere, il dibattito sul calcolo) con un totale, ed esce con 0 solo se ogni verifica passa.
`snippet=OK`: il file autonomo compila senza errori e senza alcun `sorry`, e ogni `#print axioms` al
suo interno ha prodotto un resoconto. `control=REJECTED`: i gemelli compilano senza alcun `sorry`, e
ogni blocco di controllo fallisce la compilazione per un fallimento di dimostrazione (obiettivi non
risolti, un tipo non corrispondente, una tattica fallita, `omega` o `decide` che confutano
l'obiettivo); un blocco che fallisce per un identificatore o un campo sconosciuto, o per un errore di
sintassi, viene riportato come `control=BAD-REASON` e non conta. `axioms=`: `none`, oppure solo i tre
standard. Le righe che `verify.sh` controlla sono gli id di tipo argomento di `ids.tsv` (vedi "Id e
come citare" più sotto); prima viene eseguito `tools/ids.py check`, poi gli id di ogni tabella sono
confrontati con `<topic>/snippets/` e `<topic>/controls/`.

Toolchain: la versione di Lean fissata in `lean-toolchain` (v4.37.1), installata con
[elan](https://github.com/leanprover/elan). `verify.sh` richiede l'eseguibile `lean` (impostare
`LEAN=/path/to/lean` se non è nel PATH), bash, coreutils, `grep`, `sed`, `awk` e `python3` (solo
libreria standard, per gli script in `tools/`); il suo controllo delle copie, che confronta ogni
snippet con le dichiarazioni di `Proofs/`, richiede anche `lake` e la libreria compilata prima con
`lake build` (`SKIP_COPY_CHECK=1` lo salta, e l'esecuzione termina allora con `RESULT: PARTIAL`,
uscita 3). Su Windows va eseguito da Git Bash o WSL; `tools/ids.py` usa `fcntl` dove esiste e
`msvcrt` su Windows. `lake build` compila l'intera libreria e non scarica
nulla oltre alla toolchain: la libreria non ha dipendenze. La CI esegue `lake build` (fallendo su
qualunque `sorry`), i due strumenti che leggono tutta la libreria (`tools/AxiomAudit.lean`, `tools/Ablation.lean`), `tools/SameForm.lean` e `bash verify.sh` a ogni push. Gli avvisi `not explicitly referenced` stampati da
`lake build` per ipotesi non usate sono voluti: mostrano premesse che non reggono alcun peso.

## Una raccolta propria

Chiunque può verificare le proprie argomentazioni con questo motore, in un repository proprio. Il motore
arriva come una sola dipendenza Lake: Lake scarica questo intero repository, strumenti compresi, in
`.lake/packages/tollens/`.

1. `lakefile.toml` richiede il motore e dichiara la propria libreria (un nome qualsiasi tranne `Proofs`,
   che è quello del motore):

   ```toml
   name = "my-arguments"
   defaultTargets = ["MyArguments"]
   [[require]]
   name = "tollens"
   git = "https://github.com/marcodelpin/tollens"
   rev = "<a commit of tollens>"
   [[lean_lib]]
   name = "MyArguments"
   ```
2. `topics.tsv` ha una riga per tema: la cartella, la cartella della libreria, le due pagine, i controlli
   richiesti. `repo.tsv` ha il nome, l'indirizzo e il primo numero degli id. Campi: `tools/topics.py`.
3. `ids.tsv` e le tabelle di `tools/` (`controls.tsv`, `ablation.tsv`) descrivono le righe, come qui.
   `repo.tsv` richiede anche `elsewhere` (`-` se non c'è un altro registro). La maggior parte dei commenti ai teoremi
   deve aprirsi con l'id e il verdetto, come in `A0001 (VALID)`. `tools/ablation-report.tsv` è scritto, dopo `lake build`, da
   `ABLATION_OUT=. lake env lean $(python3 .lake/packages/tollens/tools/lean_entry.py Ablation)`.
4. `verify.sh` è un solo comando: `exec bash .lake/packages/tollens/verify.sh "$@"`. Si eseguono `lake update`,
   `lake build`, `bash verify.sh`.

[tollens-debates](https://github.com/marcodelpin/tollens-debates) è un esempio completo; le ragioni sono in [ADR 0006](docs/adr/0006-two-repositories.it.md).

## Id e come citare

Ogni elemento ha un id unico in tutto il progetto: una lettera per il TIPO di elemento seguita da un
numero progressivo di quattro cifre. L'argomento non fa parte dell'id, così un id non cambia quando
una riga riceve un'altra etichetta o compare in un secondo dominio.

| Lettera | Tipo | Esempio |
|---|---|---|
| A | argomento: una riga verificata (uno snippet, un controllo negativo, un verdetto) | A0045 |
| F | fonte: un libro, un articolo, una sentenza, una legge, una formalizzazione citata da una riga (registrate per ogni pagina di tema di questo repository) | F0014 |
| P | premessa (riservata, non ancora assegnata) | |
| C | concetto (riservata, non ancora assegnata) | |

Il registro è `ids.tsv` nella radice del repository, una riga per elemento, separata da tabulazioni:
`id kind themes path title alias`. `themes` contiene le etichette di argomento, anche più d'una per
elemento (per esempio `classics,classics/condorcet,social-choice` per il paradosso di Condorcet): la
prima è la cartella della riga, le altre dicono dove altro appartiene. `path` è lo snippet di un
argomento, o il documento che cita per primo una fonte. `alias` è il codice che una riga aveva prima
degli id (K1-K59 nelle argomentazioni classiche, S1-S10 nella scelta sociale, V1-V9 nella vaghezza); ogni tabella lo mostra una volta per riga come
"(era K12)".

I due repository hanno una sola numerazione, e nessun id è cambiato quando le 63 righe si sono spostate. Gli
id nuovi stanno sotto 5000 qui e da 5000 in su in [tollens-debates](https://github.com/marcodelpin/tollens-debates). `ids-elsewhere.tsv` elenca gli id che
vivono là, così nessuno è usato due volte e `python3 tools/ids.py resolve A0001` risponde ancora, con il nuovo
indirizzo.

- Citare una riga con il suo id: "Tollens A0045". L'id è anche il nome dei suoi file,
  `<topic>/snippets/A0045.lean` e `<topic>/controls/A0045_control.lean`.
- Risolvere un vecchio codice o un id: `python3 tools/ids.py resolve K12` stampa la riga di `ids.tsv`.
- Aggiungere un elemento: `python3 tools/ids.py next A` stampa il prossimo id libero e lo riserva
  sotto un lock, così due processi dello stesso clone non ottengono mai lo stesso numero; poi si
  aggiunge la sua riga a `ids.tsv`. Il lock vale per un solo clone: due clone separati possono
  riservare lo stesso numero, quindi un id è definitivo quando è su main (`check` lì rifiuta un
  duplicato); citare solo id che sono su main.
- `python3 tools/ids.py check` (eseguito da `verify.sh`) fallisce su un id duplicato, un vecchio codice
  duplicato, un file di riga senza id o un id senza i suoi file. I nomi delle dichiarazioni Lean non
  sono id e non cambiano.

### Come citare

Si citano due cose: la versione di Tollens e l'id dell'elemento.

- La versione: `CITATION.cff` nella radice del repository contiene i metadati (titolo, autore,
  ripartizione delle licenze nel suo messaggio, repository, versione); GitHub lo mostra come "Cite this repository". Ogni release
  ha un DOI su Zenodo: si cita il DOI della versione usata invece dell'indirizzo del repository.
  Versione 1.1: https://doi.org/10.5281/zenodo.25031240. Versione 1.0: https://doi.org/10.5281/zenodo.25011866. Tutte le versioni (porta all'ultima): https://doi.org/10.5281/zenodo.25011865.
- L'elemento: il suo id, per esempio "Tollens 1.1.0, A0045". Un vecchio codice (K12, S3, ...) si
  risolve ancora: si cerca nella colonna `alias` di `ids.tsv` oppure si esegue
  `python3 tools/ids.py resolve K12`.
- Un file esatto: quando una citazione deve indicare un singolo file così com'era (uno snippet, un
  controllo, una tabella), si aggiunge il suo SWHID di Software Heritage
  (https://archive.softwareheritage.org), che identifica esattamente quel contenuto indipendentemente
  da questo repository.

## Limiti

- Nessuna revisione paritaria. Le dimostrazioni sono verificate a macchina; la scelta delle premesse,
  le letture delle fonti, l'esattezza e la lealtà delle citazioni no.
- Su quattro temi (is-ought, personal-identity, knowledge, calculation) un programma ha cercato le citazioni
  nelle fonti, e `tools/quotes.tsv` conserva il risultato. Il file contiene 601 testi tra virgolette: 256 sono
  stati trovati in una fonte, 143 sono traduzioni fatte da questo repository, 14 non sono stati trovati dalla
  macchina, 1 ha una fonte che la macchina non sa leggere e 187 non sono citazioni (una parola menzionata, una
  glossa, un titolo). Il programma confronta le parole, non la punteggiatura né il significato; le etichette e
  i motivi scritti nel file sono giudizi. `tools/source-copies.tsv` dice quale copia di ogni fonte è stata letta
  ([ADR 0010](docs/adr/0010-source-copies.it.md)). `verify.sh` controlla soltanto che le pagine abbiano ancora i testi
  di quel file; la ricerca nelle fonti richiede la rete e si esegue a mano (`tools/quotes.py --fetch`). Le
  citazioni delle altre cartelle sono contate, non cercate.
- Un teorema compila anche quando una premessa è formulata male: controllare che ogni premessa dica
  ciò che si intende.
- Una formalizzazione è una lettura di un'argomentazione. Dove un testo ammette più letture, il file
  del dominio nomina quella usata, e altre letture possono dare altri verdetti.
- Di chi è il passo, dove una conclusione non segue, è registrato per le righe che si aprono con INVALID; gli
  altri teoremi INVALID sono elencati in [`docs/STEPS.it.md`](docs/STEPS.it.md) come ancora senza risposta. Le
  risposte sono letture nostre, e `tools/steps.py` ne controlla solo la forma
  ([ADR 0009](docs/adr/0009-whose-step.it.md)).
- Le premesse empiriche non sono mai dimostrate, e non tutte sono ancora etichettate e corredate di
  fonte. Una riga arriva alla profondità 2 in uno di due modi: un punto della sezione "Le premesse
  in parole e le loro fonti" della pagina del suo argomento nomina la riga, e allora le righe
  `[fact]` del suo snippet non sono verificate una per una; oppure ogni riga di etichetta `[fact]`
  del suo snippet riporta una fonte (un URL, il prefisso `doi:`, un anno in qualunque
  punto della riga, anche uno che fa parte del fatto stesso, o un id di fonte registrato in
  `ids.tsv`: è verificata solo la forma). In entrambi i modi la riga resta a profondità 1 quando `tools/premises.tsv`
  registra una sua premessa come fatto senza fonte, salvo che l'etichetta dichiari una condizione del caso
  ([ADR 0008](docs/adr/0008-depth-of-recorded-facts.it.md)). Per una riga sotto la profondità 2, la nota
  di stato in `ids.tsv` nomina una premessa senza riga di etichetta o un fatto senza fonte. Un
  verdetto che dipende da una premessa empirica vale quanto quella premessa.
- Il nucleo di Lean 4 non ha i numeri reali: le premesse quantitative usano numeri interi su una scala
  dichiarata.
- Tre livelli, tre ambiti (vedere `docs/adr/0002-verifier-scope.it.md`):
  - **Lean** verifica le dimostrazioni: ogni snippet compila senza alcun `sorry`, quindi i suoi
    teoremi seguono dalle sue premesse, e ogni controllo negativo viene respinto. Un controllo
    `proof-only` respinto mostra che la dimostrazione dipende da ciò che il controllo cambia: la
    premessa che toglie oppure, dove il teorema non ha premesse (un fatto calcolato, un
    contromodello), la forma opposta che afferma; un controllo `model:` respinto mostra una
    proprietà del modello o contromodello che nomina (`tools/controls.tsv`, colonna `claim`), e può
    non togliere alcuna premessa.
  - **`verify.sh`** esegue un elenco fisso di controlli testuali sulla registrazione, scritti per
    gli errori in buona fede di un autore attento: id, citazioni dei teoremi, parole chiave del
    verdetto e presenza di un qualificatore dopo ciascuna nelle due lingue, percorsi nelle
    intestazioni degli snippet, classi dei controlli, prove della profondità, disposizioni e numeri
    delle righe giuridiche (oggi in tollens-debates). Ogni controllo legge il testo per schemi: coglie le sviste per cui è
    stato scritto, non ogni svista (i limiti noti sono elencati sotto), e non è una protezione
    contro modifiche costruite per superarlo.
  - **Nessuno verifica automaticamente** che il testo di una riga dica ciò che il suo teorema
    enuncia: se una posizione è descritta in modo equo, se un qualificatore, una negazione o un
    numero appartengono all'affermazione a cui sono legati, se una premessa è formulata come si
    intende. Lo verificano delle persone; riga e snippet sono entrambi pubblici e si possono
    confrontare.
- Limiti noti dei controlli di `verify.sh`, per sviste che un autore può commettere: le celle
  Teoremi delle due lingue devono scrivere ogni nome allo stesso modo (un codice breve in una lingua
  e il suo nome qualificato nell'altra sono segnalati come differenza), e un codice dopo una virgola
  seguita da congiunzione (`TR1, KS3, or V4`) non è letto; un verdetto conta come qualificato quando
  una parola qualsiasi segue la sua parola chiave, quindi ciò che il qualificatore dice non è
  confrontato e le parole poste prima di una parola chiave successiva sono attribuite al verdetto
  precedente; un'etichetta è letta solo su una riga di commento a sé, sopra il teorema o fra i suoi
  binder, e un teorema che nessun commento nomina e di cui nessuna ipotesi è etichettata non è
  verificato per le etichette; una parentesi quadra che non è un tipo elencato (un `[fcat]` scritto
  male, o un'etichetta propria dell'argomento come `[tolerance]`) non richiede una fonte; in una
  riga giuridica una disposizione con prefisso letterale (`L2212-1`) è confrontata solo dopo il
  trattino, la fine di un intervallo di disposizioni con lettera (`243A-243C`) non è confrontata, e
  un intervallo italiano scritto in parole (`dalla 13a alla 20a settimana`) è segnalato come
  differenza; un file di test passa quando almeno uno dei suoi test viene eseguito.
- Classi di lacune di `verify.sh`, fuori dal suo ambito: una riga nascosta in un blocco recintato o
  racchiuso in HTML, o rientrata a mano; una barra verticale con escape dentro una cella; un
  intervallo di codici di teoremi rovesciato o lacunoso; una dichiarazione messa davanti a un
  controllo perché il suo errore fornisca il fallimento atteso; un nome di controllo che contiene
  soltanto la parola `control`; un controllo negativo che può passare per un fallimento diverso da
  quello previsto; una voce `model:` del manifesto dei controlli, di cui si verifica l'esistenza ma
  non che valga nel caso per cui è citata; due codici o due numeri scambiati dentro una stessa
  cella; una voce del registro spostata in un commento HTML.
- La copertura delle premesse non è misurata. Il conteggio di copertura
  (`python3 tools/claims.py coverage`) trova 223 ipotesi dei teoremi citati il cui nome non compare
  nelle pagine degli argomenti; una pagina può enunciare una premessa con altre parole, quindi il
  conteggio non misura le premesse davvero omesse. Un campione di 15, preso su un conteggio
  precedente che comprendeva le righe ora in tollens-debates, ne ha trovate 2 non dette con altre parole e 1 detta in parte; sul
  conteggio attuale nessun campione è stato misurato, e la quota sul totale delle ipotesi non è
  nota.

## Licenza

Codice (sorgenti Lean, `verify.sh`, file di build): MIT, vedere `LICENSE`. Testi (i documenti
Markdown): CC BY 4.0, vedere `LICENSE-CONTENT`. Le citazioni da opere di terzi restano soggette ai
propri termini. `CITATION.cff` non ha il campo `license`: il Citation File Format legge quel campo come la licenza
dell'intera opera (e un elenco di licenze come alternative), quindi MIT lì varrebbe anche per i
testi; la ripartizione qui sopra è scritta nel suo `message`.
