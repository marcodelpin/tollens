[English](ANALYSIS-TEMPLATE.md) | **Italiano**

# Modello di pagina di analisi

Lo scheletro di una pagina di analisi fatta con Tollens, e la lista di controllo della regola 5.3
della [guida al metodo](METHOD.it.md). Copiare il blocco qui sotto nella pagina, sostituire ogni
`<...>` e mantenere le sezioni in quest'ordine. Una sezione che non si applica (una sezione D per un
singolo testo pubblicato) si omette, e la lista di controllo lo dice con "n/a". I numeri delle regole
rimandano alla guida al metodo.

````markdown
# <Titolo: che cosa si analizza, in poche parole>

**Sinossi.** <Che cosa è stato analizzato e la sua dimensione; che cosa il metodo dice e non dice
(4.2); i risultati principali in pochi punti; chi l'ha preparato e con quali strumenti (1.4).> (4.10:
questa è la pagina 1; segue un'interruzione di pagina.)

Lean <versione di lean-toolchain>, solo il nucleo. Guida al metodo v<N>.
Stato dell'analisi: <riga di stato di tools/depth.py, oppure "non ancora registrata in ids.tsv">.
Livello di ricerca: <0 | 1 | 2 | 3> (<il numero di premesse di fatto che raggiungono un livello più
alto, se ce ne sono; il limite al livello 2, il punto di arresto al livello 3>) (2.9).

## Come leggere questa pagina (4.1)

- **Posizione N**: una linea di ragionamento ricomposta a partire dalle unità elencate, non una
  persona (2.1).
- **Un numero da solo** (12): un'unità del registro, <un messaggio | un paragrafo> (1.2).
- **`<PREFISSO>1_<nome>` ... `<PREFISSO>n_<nome>`**: i teoremi di questa pagina, nell'ordine della
  pagina (3.1).
  <Una riga per ogni altra famiglia di codici o nome in carattere di codice usato nella pagina; una
  riga per ogni vecchio codice che collide con un altro significato.>
- **Etichette**: `[fact]` un'affermazione sul mondo; `[moral premise]` un valore; `[definition]`
  una scelta di parole; `[taste]` una preferenza, senza nulla da risolvere e tenuta fuori dai
  verdetti; RICOSTRUITA: nessuna unità la enuncia, aggiunta perché l'argomento segua (2.2).
- **Verdetti**: VALIDO, INVALIDO, INCONSISTENTE, CONSISTENTE, CONDIZIONALE, come nel README. VALIDO
  significa che la conclusione segue dalle premesse, non che è vera (4.2). Ogni verdetto ha il
  colore di ciò che Lean ha prodotto per esso (una dimostrazione, un controesempio, una
  dimostrazione di False, un modello), non della sua verità (4.8).
- **Marche** (4.9): `*` (solo VALIDO) una premessa di fatto ha meno prove di quante ne richiede quel
  tipo di affermazione; `+` una premessa è RICOSTRUITA; `=` (solo VALIDO, viste di una coppia) una
  premessa che entrambe le parti accettano, non verificata. Una marca non è una parola del verdetto.
  `*1/2`: una premessa di fatto ha prove di grado 1 dove quel tipo di affermazione ne richiede 2
  (scala 0-4). Trovato / richiesto; non è una probabilità. Ogni etichetta conserva la
  tinta del verdetto; bordo: nessuna marca pieno; `*` tratteggiato; `=` da sola doppio; `+` da sola
  punteggiato.
- **Classi delle affermazioni** (2.7): classe G accusa grave, richiede 4; classe X straordinaria,
  richiede 4; classe H danno o tendenza con una causa, richiede 3; classe P popolazione, richiede 2;
  classe O ordinaria, richiede 1 (2 se contestata); classe S dichiarazione su di sé, richiede 1;
  classe T gusto, non richiede nulla. Le lettere di classe non sono lettere di ambito.
- **Grado di prova** (2.8): 0 nessuna; 1 detto; 2 un solo studio letto alla fonte; 3 replicata; 4
  corpus. Misura le prove lette, non la verità dell'affermazione.
- **Livello di ricerca** (2.9): 0 solo il testo; 1 fonti citate controllate; 2 ricerca delimitata; 3
  ricerca completa.
- **Colori** (4.8): <una riga per colore: che cosa marca, e la lettera, la parola o la marca che
  porta lo stesso significato; il rapporto di contrasto del suo testo>.
- **Lettere dei partecipanti** (D, solo nella vista per partecipanti, 1.3): <A, B, ...: pseudonimi,
  un colore ciascuno, lo stesso in ogni pagina; una riga per ogni lettera che qui significa anche
  qualcos'altro (3.1)>.

## Il testo (1.1, 1.2, 1.4, 1.5)

- Fonte: <id F, oppure "una discussione privata, non pubblicata">.
- Unità: <n>, numerate dalla prima letta; ancora troncate: <0 | elenco>.
  <Se non 0: "Ogni rilievo qui sotto vale in questo registro.">
- Mittenti (D, 1.5): confermati per <n> unità su <m> (<k> con l'intestazione propria, <j> per
  adiacenza in una sola vista); non risolti: <0 | elenco>. Il registro per unità delle prove è
  riservato.
- Copia per i partecipanti (D, 1.3): pseudonimi <mostrati | non mostrati>, deciso dal committente
  il <data>.
- Autore di questa analisi: <interesse nella questione>; <unità scritte dall'autore, se ce ne sono>.
- Uso dell'IA: <che cosa è stato scritto con l'assistenza dell'IA, e chi l'ha controllato>.

## Posizioni (2.1)

- **Posizione 1** (unità <elenco>): <la linea di ragionamento, una o due frasi>.
- **Posizione 2** (unità <elenco>): <...>.

## Partecipanti (D, solo nella vista per partecipanti, 1.3, 1.5, 2.1)

| prova sul registro | partecipante A | partecipante B |
|---|---|---|
| <n. la domanda> | <risultato per affermazione, con i numeri delle unità confermate> | <...> |

<Solo risultati di prove: nessun totale, nessun punteggio, nessuna classifica dei partecipanti. Le
unità con il mittente non risolto non si usano (1.5).>

## Teoremi (4.3)

### <PREFISSO>1_<nome>

1. **Verdetto.** <VERDETTO><marche calcolate dal registro delle premesse, 4.9>, <su che cosa si
   reggono le sue premesse, nei termini della 2.3> (4.2). <Una nota per marca, con le parole della
   4.9; per `*`, la formula di ricerca della 2.9.>
2. **Domanda.** <la domanda a cui il teorema risponde>.
3. **Argomento.** <premessa per premessa, con il suo nome Lean, la sua etichetta e le sue unità>.
4. **Che cosa mostra.** <...>.
5. **Che cosa resta aperto.** <...>.

<Un blocco per teorema. Dove un'unità ha due letture, un teorema per lettura (2.4).>

## Le premesse e il loro stato (2.3, 2.6, 2.7, 2.8, 2.9)

| premessa (nome Lean) | etichetta | stato nel registro | unità | classe (motivazione) | richiesto | grado | cercata | riscontro esterno, aggiunto da chi fa l'analisi |
|---|---|---|---|---|---|---|---|---|
| `<nome>` | `[fact]` | fonte indicata: <id F o riferimento> / nessuna fonte indicata / RICOSTRUITA / contestata dall'unità <n> | <unità> | classe <G / X / H / P / O / S / T> (<domande con le risposte in ordine, parole che hanno dato il sì citate; classe X: id delle fonti contrarie>; <retrospettiva, se fissata dopo le prove>) | <0-4 / nessuno> | <0-4> | <sì / no; solo ai livelli 2 e 3> | <nessuno | studio n: la sostiene / la contraddice / un'altra popolazione> |

<Una premessa che non è `[fact]` ha "-" nelle colonne classe, richiesto, grado e cercata.>
Teoremi la cui marca cambia con la classe vicina (2.7): <elenco, con la classe che la cambia |
nessuno>.

## Riscontri esterni, aggiunti da chi fa l'analisi (2.6)

| studio | anno | sede | popolazione | letto alla fonte primaria | tipo, gruppo, dati, replica | riguarda | rapporto |
|---|---|---|---|---|---|---|---|
| studio <n>: <titolo o riferimento> | <anno> | <rivista, editore, istituzione> | <chi o che cosa ha misurato> | <sì, per intero | solo l'abstract | no, solo un riassunto> | <tipo; gruppo; insieme di dati; replica lo studio m / nessuno> | `<premessa>` | <la sostiene | la contraddice | un'altra popolazione> |

<Trovati da chi fa l'analisi, non indicati da alcuna unità; non attribuiti ad alcun partecipante né
all'autore del testo.>

## Rilievi (2.5, 4.6)

| prova sul registro | Posizione 1 | Posizione 2 |
|---|---|---|
| <n. la domanda> | <risultato, con i numeri delle unità> | <risultato, con i numeri delle unità> |

<Un'affermazione su un gruppo porta il suo conteggio e i numeri delle sue unità (4.6).>

## Mappa dei disaccordi (4.7)

### Posizione 1 e Posizione 2

| nodo | tipo | come si potrebbe risolvere | unità |
|---|---|---|---|
| `<affermazione>` | <fatto / definizione / morale / gusto> | <fatto: i dati o lo studio che lo deciderebbero / definizione: i termini su cui accordarsi / morale: si argomenta, può restare aperto / gusto: una preferenza, nulla da risolvere, in nessun verdetto> | <unità> |

D'accordo: <le affermazioni che entrambe le parti sostengono, con le unità | nulla trovato nel
registro>.
D'accordo, non verificato (4.7, 4.9): <`<premessa>` (classe <c>: serve grado r, ha g; unità di
ciascuna parte) | nessuno>.
Verdetti in questa coppia (4.9): <`<teorema>`: VERDETTO con le sue marche in questa coppia, `=` al
posto di `*` per il terreno comune, `=*` per le classi G e X>.

<Un blocco per ogni coppia di posizioni in disaccordo; D, solo nella vista per partecipanti: un
blocco per ogni coppia di partecipanti, su unità confermate (1.5).>

## A che cosa rinuncia ciascuna parte (4.5)

- **Posizione 1**: <le premesse che lascia cadere se si accetta un rilievo contro di essa>.
- **Posizione 2**: <...>.

## Revisione (5.1, 5.2)

- Revisione umana: <nessuna finora | chiesta a chi sostiene le posizioni il <data>; premesse negate: <elenco>>.
- Consenso alla pubblicazione: <n/a | registrato il <data>>.

## Lista di controllo (5.3)

<La lista di controllo qui sotto, compilata.>
````

## Lista di controllo della regola 5.3

A ogni riga si risponde "sì", "no" (con il motivo) oppure "n/a" (con l'ambito che non si applica).

| regola | domanda | risposta |
|---|---|---|
| 1.1 | Ogni unità è recuperata per intero, oppure le unità troncate sono elencate e i rilievi marcati "in questo registro"? | |
| 1.2 | Le unità sono numerate una sola volta, e ogni numero da solo nella pagina cade nell'intervallo? | |
| 1.3 | D: i partecipanti sono assenti per nome da ogni file pubblicato, e le citazioni tolgono il destinatario? La decisione del committente sulla copia per i partecipanti è registrata con la sua data, e una pagina pubblica è priva di vista per partecipanti? | |
| 1.4 | Sono dichiarati l'interesse di chi fa l'analisi e l'uso dell'IA, e le unità di chi fa l'analisi sono citate come tali? | |
| 1.5 | D: il mittente di ogni unità è confermato con l'intestazione propria o per adiacenza in una sola vista, mai trasportato da una vista all'altra, con le unità non risolte marcate e le prove per unità conservate? | |
| 2.1 | Ogni posizione elenca almeno un'unità (T: cita il suo id di fonte)? D: ogni risultato su un partecipante è il risultato di una prova sul registro con i numeri delle unità, senza totali, punteggi o classifiche? | |
| 2.2 | Ogni premessa è etichettata (`[fact]`, `[moral premise]`, `[definition]`, `[taste]` o un'etichetta dell'argomento), e ogni premessa aggiunta è marcata RICOSTRUITA? | |
| 2.3 | Ogni ipotesi Lean di un teorema citato ha una riga di stato, che descrive solo il registro? | |
| 2.4 | Ogni unità con due letture ha un teorema per lettura? | |
| 2.5 | D: ogni prova sul registro è stata applicata a ogni posizione, compresa quella di chi fa l'analisi, senza etichette di fallacia su una persona? | |
| 2.6 | Ogni studio aggiunto da chi fa l'analisi è registrato con anno, sede, popolazione e lettura alla fonte primaria, non attribuito ad alcun partecipante, e tenuto fuori dalla colonna dello stato? | |
| 2.7 | Ogni premessa `[fact]` di un teorema citato ha una classe, un grado richiesto e una motivazione con le risposte alle domande in ordine, fissata prima di leggerne le prove e alla cieca rispetto a chi la sostiene (oppure dichiarata retrospettiva)? Ogni motivazione di classe X cita fonti contrarie di grado 3 o più, e sono elencati i teoremi che cambiano con la classe vicina? | |
| 2.8 | Ogni premessa `[fact]` di un teorema citato ha un grado di prova sulle prove lette, con ogni fonte contata registrata per tipo, gruppo, insieme di dati, replicazione e lettura, e ogni teorema prende il grado più basso delle sue premesse di fatto? | |
| 2.9 | La riga di stato dichiara il livello di ricerca, il livello più basso dove non vale per ogni premessa di fatto con il numero di quelle che raggiungono il più alto, e ogni fonte mancante è descritta con ciò che è stato fatto, mai come inesistente? | |
| 2.10 | Ogni fonte a cui la pagina attribuisce un'affermazione è stata aperta, oppure è nominata come non ottenuta con ciò che si è tentato (copia aperta dell'editore, archivio istituzionale, preprint, pagina dell'autore, testi e copie salvate di archive.org)? | |
| 3.1 | La pagina usa un solo schema di codici, senza lettere che significano già qualcosa per il suo lettore? | |
| 3.2 | Ogni verdetto è una delle cinque parole, e i controesempi sono nominati come prova di INVALIDO? | |
| 3.4 | Ogni teorema citato come INVALIDO ha la sua scheda in `tools/steps.tsv`, che dice se il testo compie il passo, segnala la lacuna o non enuncia il passo in questa forma? | |
| 4.1 | La pagina si apre con "Come leggere questa pagina", che copre ogni codice, etichetta, parola del verdetto, numero da solo, nome in carattere di codice, colore, lettera di pseudonimo, marca, classe delle affermazioni, la scala del grado e il livello di ricerca? | |
| 4.2 | Ogni riga di verdetto, per ogni teorema, dice su che cosa si reggono le sue premesse? | |
| 4.3 | Ogni teorema ha i cinque campi? | |
| 4.4 | La pagina è priva di frasi rivolte a un lettore, con i punti interni tenuti in un file interno? | |
| 4.5 | D: il riassunto riporta i rilievi con i numeri delle unità e, per ogni posizione, a che cosa rinuncia ciascuna parte? | |
| 4.6 | Ogni affermazione su un gruppo porta il suo conteggio e i numeri delle sue unità? | |
| 4.7 | Ogni coppia di posizioni in disaccordo (D: e di partecipanti, in una vista per partecipanti) ha i suoi nodi, ciascuno con un tipo (fatto, definizione, morale, gusto) e il modo in cui si potrebbe risolvere, e ciò su cui le due parti sono d'accordo, con il terreno comune non verificato elencato a parte? Ogni nodo di gusto è tenuto fuori dai verdetti? | |
| 4.8 | Ogni colore è accompagnato da una lettera, una parola o una marca, la pagina si legge allo stesso modo in scala di grigi e su carta, i rapporti di contrasto sono registrati, e ogni verdetto ha i colori di ciò che Lean ha prodotto per esso? | |
| 4.9 | Ogni verdetto porta le marche che il suo registro delle premesse dà (`*` con il suo numero, `+`, e `=` nelle viste di una coppia), ciascuna con la sua nota, con `*` e `=` solo su VALIDO? | |
| 4.10 | La pagina 1 è una copertina con titolo e sinossi dei risultati, riga di stato e legenda aprono la pagina 2, le sezioni principali cominciano su una pagina nuova, blocchi di teorema, righe di tabella, legenda e riga di stato non si dividono, le etichette dei verdetti conservano il colore in stampa, e il materiale per un solo pubblico è in appendice? | |
| 4.11 | La riga della fonte dice che il testo è stato analizzato per intero, oppure nomina ciò che manca e il suo effetto, senza nomi di strumenti, file, test o note di revisione nel testo? | |
| 5.1 | A chi sostiene le posizioni è stato chiesto "questa è una tua premessa?", oppure la pagina dice "revisione umana: nessuna finora"? | |
| 5.2 | D: il consenso dei partecipanti è registrato prima della pubblicazione? | |
| 5.3 | La pagina dichiara la versione della guida al metodo accanto alla riga della versione di Lean, e il suo livello di ricerca nella riga di stato? | |
