[English](METHOD.md) | **Italiano**

# Guida al metodo - come si fa l'analisi di un testo con Tollens

Versione della guida al metodo: **21** (2026-12-25)

Questa guida è il procedimento da seguire quando si usa Tollens per analizzare un testo: un testo
pubblicato (un articolo, una sentenza, un editoriale) o una discussione fra più persone. È scritta
per chi fa l'analisi, una persona o un agente di IA, e viene raffinata nel tempo: ogni
raffinamento cambia una regola, alza la versione e aggiunge una riga al registro dei raffinamenti
in fondo. Il `README.md` principale dice che cosa verifica Lean e che cosa significano le parole
del verdetto; questa guida dice come il testo viene raccolto, mappato, formalizzato, presentato e
rivisto, prima e dopo l'esecuzione di Lean. Lo scheletro della pagina e la lista di controllo sono
in [`ANALYSIS-TEMPLATE.it.md`](ANALYSIS-TEMPLATE.it.md).

## Termini

- **Unità**: il pezzo più piccolo del testo che viene citato: un messaggio di una discussione, un
  paragrafo di un testo pubblicato.
- **Registro**: il testo raccolto, con le unità numerate (regola 1.2).
- **Posizione**: una linea di ragionamento ricomposta a partire da unità elencate (regola 2.1).
- **Prova sul registro**: una domanda posta a ogni posizione confrontandola con il registro, per
  esempio "qualche unità indica una fonte per questo fatto?", "qualche unità risponde a questa
  obiezione?", "il riassunto di questa posizione corrisponde alle unità che cita?". Un'analisi
  elenca le sue prove sul registro una volta, numerate, e applica ciascuna a ogni posizione
  (regola 2.5).
- **Vista per partecipanti**: una vista del registro di una discussione che mostra il mittente di
  ogni unità con il suo pseudonimo (regole 1.3, 1.5). Le altre viste mostrano solo le posizioni.
- **Committente**: chi ha chiesto l'analisi.
- **Nodo**: un'affermazione che una parte di un disaccordo sostiene e l'altra nega o non ha (regola
  4.7).
- **Riscontro aggiunto da chi fa l'analisi**: uno studio o un insieme di dati che chi fa l'analisi
  ha trovato e che nessuna unità del registro indica (regola 2.6).
- **Classe dell'affermazione**: il tipo di un'affermazione di fatto, che fissa il grado di prova di
  cui l'affermazione ha bisogno (il suo **grado richiesto**): classe G, X, H, P, O, S o T (regola
  2.7). Una lettera di classe si scrive sempre dopo la parola "classe" o nella colonna della classe,
  perché non venga letta come una lettera di ambito.
- **Grado di prova**: un numero da 0 a 4 che misura l'insieme delle prove lette per una premessa di
  fatto (regola 2.8); non è una probabilità e non dice nulla sulla verità.
- **Livello di ricerca**: fin dove sono state cercate le fonti di un'analisi, da 0 (solo il testo)
  a 3 (ricerca completa), dichiarato nella riga di stato (regola 2.9).
- **Terreno comune** di una coppia: una premessa di fatto che almeno un sostenitore di ciascuna parte
  della coppia afferma o concede (regole 4.7, 4.9).
- **Marca**: un segno dopo la parola del verdetto (`*`, `+`, `=`), calcolato dal registro delle
  premesse, che dice su che cosa si regge il verdetto (regola 4.9). Una marca non è una parola del
  verdetto.
- **Ambito** di una regola: **G** ogni analisi; **D** solo l'analisi di una discussione; **T** la
  variante per un singolo testo pubblicato, indicata dove differisce da G.
- **Controllo**: come si trova una violazione. *Meccanico*: la trova uno script di questo
  repository (lo script è nominato). *Scritto*: chi fa l'analisi lo conferma nella lista di
  controllo della pagina, e un revisore può confermarlo leggendo. Dove un controllo meccanico è
  previsto ma non ancora scritto, la regola lo dice; fino ad allora il controllo è scritto.

## 1. Raccogliere

### 1.1 Recuperare prima il testo intero (G)

- **Regola.** Recuperare ogni unità per intero prima di scrivere qualunque rilievo. Elencare le
  unità ancora troncate (un'anteprima esportata, una citazione compressa, una pagina dietro un
  paywall); finché l'elenco non è vuoto, ogni rilievo vale "in questo registro" e lo dice.
- **Perché.** Un verdetto su un'unità troncata giudica un altro testo: la frase mancante può essere
  la premessa o la riserva su cui il verdetto si regge.
- **Esempio.** Nell'esportazione un messaggio finisce con "..."; il messaggio intero aggiunge "ma
  solo per il lavoro pagato". La lettura "chi scrive respinge la pratica" diventa "chi scrive la
  respinge per il lavoro pagato".
- **Controllo.** Scritto: un indicatore "troncata: sì/no" per ogni unità del registro; la pagina
  indica quante unità sono ancora troncate.

### 1.2 Numerare le unità una sola volta (G)

- **Regola.** Numerare le unità una sola volta, in ordine, dalla prima letta; i numeri non cambiano
  più. Nelle pagine un numero da solo indica sempre un'unità, e ogni altro numero porta la sua
  unità di misura o il suo nome.
- **Perché.** Un registro rinumerato rompe ogni citazione già scritta, e un numero da solo che a
  volte è un'unità e a volte un conteggio viene letto nel modo sbagliato.
- **Esempio.** "La Posizione 2 si regge su 7 e 12" indica le unità 7 e 12; "sette messaggi" è un
  conteggio.
- **Controllo.** Scritto: ogni riferimento a un'unità nella pagina cade nell'intervallo numerato.

### 1.3 I partecipanti restano riservati (D)

- **Regola.** I partecipanti a una discussione ricevono pseudonimi conservati in un file riservato,
  fuori dalle pagine pubblicate; nessun nome compare in alcun risultato; una citazione toglie la
  persona a cui è rivolta. Una vista per partecipanti può mostrare lo pseudonimo del mittente di
  ogni unità, con un colore stabile per ogni partecipante, lo stesso in ogni pagina dell'analisi
  (regola 4.8); le lettere degli pseudonimi sono elencate nella legenda (regola 4.1), e una lettera
  che per il lettore significa anche qualcos'altro (regola 3.1) riceve una riga di legenda che dice
  quale è quale. Il registro riservato può contenere una vista per partecipanti. Se la copia
  scritta per i partecipanti ne contenga una lo decide il committente, analisi per analisi, e la
  decisione è registrata con la sua data. Una pagina pubblica non ne contiene nessuna.
- **Perché.** Si giudicano le posizioni, non le persone. Senza i mittenti un partecipante non
  capisce chi dice che cosa, né vede la propria linea di ragionamento; in un gruppo piccolo uno
  pseudonimo si può ricondurre a una persona, quindi che cosa vede il gruppo lo decide il
  committente, non chi fa l'analisi.
- **Esempio.** "Come ti ho detto, <nome>, la licenza lo vieta" si cita come "la licenza lo vieta"
  (unità 14). Nella vista per partecipanti la stessa unità appare come `B-14`, nel colore di B.
- **Controllo.** Scritto: i file pubblicati sono confrontati con l'elenco riservato dei nomi prima
  di ogni commit; l'elenco resta fuori dal repository. La decisione del committente sulla copia
  per i partecipanti è registrata nel file interno, con la sua data.

### 1.4 Dichiarare chi fa l'analisi (G)

- **Regola.** La pagina dichiara l'interesse di chi fa l'analisi nella questione e come è stata
  usata l'IA. Quando chi fa l'analisi ha anche preso parte alla discussione, le sue unità sono
  citate come "dell'autore di questa analisi" e sono sottoposte alle stesse prove delle altre.
- **Perché.** Un lettore pesa diversamente un'analisi quando il suo autore sostiene una delle
  posizioni; dichiararlo è la condizione per provare quelle unità allo stesso modo.
- **Esempio.** "L'autore di questa analisi ha scritto le unità 5 e 9 e sostiene la Posizione 1. La
  formalizzazione e la bozza del testo sono state scritte con l'assistenza dell'IA e controllate
  dall'autore."
- **Controllo.** Scritto: i due campi del modello sono compilati.

### 1.5 Confermare dal registro il mittente di ogni unità (D)

- **Regola.** Il mittente di ogni unità si conferma dal registro: con l'intestazione con il nome
  dell'unità stessa, oppure con la sua adiacenza a un'unità dal mittente confermato, osservata in
  una sola vista (una schermata, una pagina, un'esportazione) senza altre unità in mezzo. Un
  mittente non si trasporta mai da una vista all'altra: l'ultimo mittente di una schermata non passa
  alla prima unità della successiva. Un'unità il cui mittente non si può confermare è marcata
  "mittente non risolto", e nessuna affermazione su un partecipante (regole 2.1, 2.5, 4.7) si regge
  su di essa finché resta tale. Un registro riservato, unità per unità, conserva la prova: l'unità,
  il mittente e come è stato confermato (intestazione, oppure adiacenza in quale vista), oppure
  "non risolto".
- **Perché.** Un mittente trasportato da una vista vicina ha attribuito delle unità a un
  partecipante che il registro non mostrava come loro autore; un risultato su quel partecipante si
  sarebbe allora retto su unità che forse non aveva scritto.
- **Esempio.** "Unità 24: intestazione propria, vista 3. Unità 25: senza intestazione, segue
  l'unità 24 nella vista 3 senza nulla in mezzo: stesso mittente. Unità 26: prima unità della vista
  4, senza intestazione: mittente non risolto."
- **Controllo.** Scritto: il registro per unità ha una riga per ogni unità, ciascuna con
  un'intestazione, un'adiacenza (e la sua vista) oppure "non risolto"; la pagina indica quante unità
  non sono risolte, e ogni affermazione su un partecipante cita solo unità confermate.

## 2. Mappare

### 2.1 Una posizione è una linea di ragionamento, non una persona (D, variante T)

- **Regola.** Una posizione è una linea di ragionamento ricomposta a partire da unità elencate, e si
  chiama "Posizione N"; più partecipanti possono condividerne una, e un partecipante può sostenere
  parti di due. T: la posizione è l'argomento del testo, citato con il suo id di fonte (F0001...).
  D: in una vista per partecipanti (regola 1.3) si può provare anche la linea di ogni partecipante,
  fatta delle unità confermate come sue (regola 1.5). Se sia coerente, e se un'affermazione al suo
  interno indichi una fonte, sono prove sul registro (regola 2.5) applicate a ogni partecipante
  allo stesso modo; i loro risultati si riportano per affermazione e per partecipante, con i numeri
  delle unità, come risultati di una prova, mai come un voto, un punteggio, un totale o una
  classifica dei partecipanti.
- **Perché.** Un lettore ha preso il codice di una posizione per una persona, e ha letto un rilievo
  sulla posizione come un giudizio su qualcuno. Le posizioni nascondono anche la linea di un singolo
  partecipante, la cui coerenza è una domanda legittima; un voto o una classifica trasformerebbero
  la risposta in un giudizio sulla persona.
- **Esempio.** "Posizione 2 (unità 3, 8, 21): un'opera fatta con un generatore non è opera propria
  dell'autore." In una vista per partecipanti: "Prova 5 (la linea del partecipante è coerente?):
  partecipante B, coerente, unità 3, 8, 12; partecipante D, le unità 4 e 19 non possono valere
  insieme."
- **Controllo.** Scritto: ogni posizione elenca almeno un'unità; ogni risultato su un partecipante è
  il risultato di una prova sul registro con i numeri delle unità, senza totali, punteggi o
  posizioni in classifica.

### 2.2 Etichettare ogni premessa per tipo (G)

- **Regola.** Ogni premessa porta l'etichetta `[fact]`, `[moral premise]`, `[definition]` o
  `[taste]` nel commento Lean che la precede (un argomento può aggiungere etichette proprie, come
  dice il README). `[taste]` marca una preferenza, una questione di gusto: nulla la risolve, e la
  regola 4.7 la tiene fuori dai verdetti. Una premessa che nessuna unità enuncia, aggiunta perché
  l'argomento segua, è marcata RICOSTRUITA (RECONSTRUCTED nei commenti Lean). Una premessa che pone soltanto il caso di cui
  parla un teorema ("c'è una svalutazione"), e per cui nessun testo è nominato, porta l'etichetta `[condition of the case]`: non è
  una tesi di nessuno. Un commento con questa etichetta che nomina un testo è rifiutato.
- **Perché.** Un lettore che respinge una conclusione deve sapere se la premessa in questione è
  un'affermazione sul mondo, un valore, una scelta di parole o una preferenza; una premessa aggiunta
  non deve passare per una premessa dell'autore.
- **Esempio.** `-- [fact] RECONSTRUCTED: the cost of the service grew after the change (no unit
  gives a figure)`. `-- [taste] the old layout looks better (unit 17)`.
- **Controllo.** Meccanico per le righe pubblicate: `tools/depth.py` legge le righe di etichetta di
  ogni teorema di una riga registrata in `ids.tsv`; richiede una fonte solo sulle righe di
  etichetta `[fact]` ed `[EMPIRICAL ...]`, quindi una riga `[taste]` non ne richiede. Una premessa che
  `tools/premises.tsv` registra come fatto senza fonte lascia la riga a profondità 1, salvo che la sua etichetta dichiari una
  condizione del caso ([ADR 0008](adr/0008-depth-of-recorded-facts.it.md)). Scritto prima che le righe siano registrate.

### 2.3 Registrare lo stato di ogni premessa (G)

- **Regola.** Ogni premessa ha uno stato: *fonte indicata* (quale), *nessuna fonte indicata*,
  RICOSTRUITA, oppure *contestata* (da quale unità). "Nessuna fonte indicata" descrive la frase, non
  la persona che l'ha scritta. Lo stato descrive il registro: un riscontro che chi fa l'analisi trova
  fuori dal registro non lo cambia, e va in una colonna a parte (regola 2.6). Quante prove abbia
  una premessa di fatto lo dice il suo grado (regola 2.8), registrato accanto allo stato, non al
  suo posto.
- **Perché.** Lo stato è ciò su cui un verdetto si regge (regola 4.2); senza di esso una premessa
  senza fonte sembra solida quanto una premessa con la fonte.
- **Esempio.** `cost_grew`: nessuna fonte indicata (unità 6); contestata dall'unità 11, che indica
  una cifra più vecchia.
- **Controllo.** Scritto: una riga di stato per ogni ipotesi Lean di ogni teorema citato. Previsto
  (meccanico): un registro delle premesse per ogni analisi, confrontato con le ipotesi che
  `tools/claims.py` già estrae dagli snippet.

### 2.4 Nominare entrambe le letture (G)

- **Regola.** Dove un'unità o un testo ammette due letture, nominarle entrambe; ogni lettura ha il
  suo teorema.
- **Perché.** Scegliere una lettura in silenzio decide il verdetto prima che Lean venga eseguito.
- **Esempio.** "Nessuno l'ha chiesto" letto come "non è stata fatta alcuna richiesta" e come
  "nessuna richiesta è stata accolta": due teoremi, `Q2_no_request_made` e
  `Q2_no_request_granted`.
- **Controllo.** Scritto: la pagina elenca le letture per ogni unità che ne ha più di una.

### 2.5 Applicare ogni prova sul registro a ogni posizione (D)

- **Regola.** Ogni prova sul registro si applica a ogni posizione, compresa quella di chi fa
  l'analisi. I risultati si riportano con i numeri delle unità; il nome di una fallacia non si
  attribuisce mai a una persona o a un messaggio.
- **Perché.** Una prova applicata a una parte sola è la scelta di un bersaglio, non una prova;
  l'etichetta di una fallacia su una persona è un verdetto sulla persona.
- **Esempio.** "Prova 3 (un'obiezione rimasta senza risposta): Posizione 1, obiezione nell'unità 10,
  nessuna unità successiva risponde. Posizione 2, obiezione nell'unità 4, risposta nell'unità 7."
- **Controllo.** Scritto: la matrice posizioni per prove sul registro non ha celle vuote.

### 2.6 Tenere separati dal registro i riscontri trovati da chi fa l'analisi (G)

- **Regola.** Uno studio o un insieme di dati che chi fa l'analisi trova, e che nessuna unità
  indica, è registrato come aggiunto da chi fa l'analisi, con l'anno, la sede di pubblicazione, la
  popolazione (chi o che cosa ha misurato) e l'indicazione se sia stato letto alla fonte primaria o
  solo attraverso un riassunto. Non è mai attribuito a un partecipante né all'autore del testo. Lo
  stato della premessa nel registro (regola 2.3, per esempio "nessuna fonte indicata nel registro")
  resta com'è; il riscontro esterno va in una colonna a parte, con il suo rapporto con la premessa:
  la sostiene, la contraddice, oppure misura un'altra popolazione.
- **Perché.** Uno studio attribuito a un partecipante cambia ciò che il registro dice che quel
  partecipante ha scritto; uno studio letto solo attraverso un riassunto può non dire ciò che il
  riassunto dice; uno studio su un'altra popolazione può non riguardare affatto l'affermazione.
- **Esempio.** "`cost_grew`: nessuna fonte indicata nel registro (unità 6). Riscontro esterno,
  aggiunto da chi fa l'analisi: un'indagine del 2024 in una rivista di settore, piccole imprese di
  un solo paese, letta alla fonte primaria; la sostiene, per quel paese soltanto."
- **Controllo.** Scritto: ogni fonte esterna ha anno, sede, popolazione, "letta alla fonte primaria:
  sì/no" e "aggiunta da chi fa l'analisi"; la colonna dello stato della regola 2.3 non nomina alcuna
  fonte esterna.

### 2.7 Classificare ogni affermazione di fatto prima di leggerne le prove (G)

- **Regola.** Ogni premessa `[fact]` riceve una classe, e la classe fissa il grado di prova (regola
  2.8) di cui la premessa ha bisogno. La classe si trova ponendo le domande seguenti in quest'ordine,
  alla formulazione stessa dell'affermazione; il primo "sì" decide.
  1. Classe G, accusa grave: accusa una persona o un gruppo identificabile di una colpa grave? Grado
     richiesto 4, da documenti o atti, con fonti indipendenti di due o più tipi che convergono; una
     sola testimonianza non basta mai, chiunque la renda.
  2. Classe X, straordinaria: contraddice un insieme nominato di prove di grado 3 o più? Grado
     richiesto 4; la motivazione cita le fonti di quell'insieme.
  3. Classe H, danno o tendenza con una causa: attribuisce un danno o una tendenza a una causa?
     Grado richiesto 3.
  4. Classe P, popolazione: è un'affermazione generale su una popolazione o su una tendenza? Grado
     richiesto 2.
  5. Classe O, ordinaria: è un singolo evento, una regola o un documento, tale che nessuno ne è
     danneggiato se è sbagliata? Grado richiesto 1, oppure 2 quando un'unità la contesta.
  6. Classe S, dichiarazione su di sé: è il resoconto che chi parla fa di una propria preferenza,
     sensazione o intenzione, non a proprio vantaggio e senza terzi coinvolti? Grado richiesto 1.
  7. Classe T, gusto: è una preferenza che nulla risolve? Nessun grado richiesto: si sostiene, non
     si prova; ha l'etichetta `[taste]` (regola 2.2) e resta fuori dai verdetti (regola 4.7).

  La gravità (classe G) e l'inverosimiglianza (classe X) sono domande separate: un'affermazione può
  essere grave e verosimile, o innocua e inverosimile. La classe si fissa prima di leggere le prove
  dell'affermazione, e alla cieca rispetto a chi la sostiene: le domande si pongono alla formulazione
  messi da parte il nome e la posizione di chi la sostiene, così le stesse parole ricevono la stessa
  classe chiunque le sostenga. Ogni classe è registrata con la sua motivazione (le domande con le
  risposte in ordine, citate le parole dell'affermazione che hanno dato il "sì", e per la classe X
  gli id delle fonti contrarie), con chi l'ha fissata e con l'indicazione se un'unità o un revisore
  la contesti; una premessa che non è `[fact]` non ha classe. Una classe fissata dopo aver letto le
  prove è dichiarata retrospettiva. Una negazione si classifica con le stesse domande: quando
  un'accusa grave ha raggiunto il grado 4, la sua negazione contraddice un insieme di prove di grado
  4, è di classe X e richiede a sua volta il grado 4. La pagina elenca i teoremi la cui marca (regola
  4.9) cambierebbe se una premessa prendesse la classe vicina alla sua nell'ordine G X H P O S T.
- **Perché.** Le stesse prove bastavano per un'affermazione ordinaria ed erano del tutto
  insufficienti per una grave, e nessuna regola diceva di quante prove abbia bisogno ciascun tipo di
  affermazione. Una classe scelta dopo aver letto le prove, o dopo aver saputo chi sostiene
  l'affermazione, si può scegliere in modo da ottenere il verdetto voluto; porre le domande in un
  ordine fisso, sulla sola formulazione, e registrare le risposte rende la scelta verificabile. La
  gravità alza la prova richiesta, come nello standard civile di prova che cresce con la serietà
  dell'accusa.
- **Esempio.** Un caso inventato. Unità 12: "il tesoriere del circolo si è tenuto le quote dei
  soci". Motivazione: "classe G sì: 'il tesoriere', 'si è tenuto le quote dei soci'". Il racconto di
  un socio (unità 14) non basta, qualunque sia il suo grado; gli estratti conto del circolo e una
  revisione contabile indipendente, due tipi di fonte che convergono, possono raggiungere il grado 4.
  Se lo raggiungono, la replica dell'unità 20, "il tesoriere non ha mai toccato le quote", è di
  classe X (contrarie: gli estratti e la revisione) e richiede anch'essa il grado 4. L'unità 3, "mi
  piace il cioccolato fondente", è di classe S: un testimone che ha visto chi parla mangiarlo dà il
  grado 1, che basta. "Il cioccolato fondente è più buono" è di classe T.
- **Controllo.** Scritto: ogni premessa `[fact]` di un teorema citato ha una classe, un grado
  richiesto e una motivazione con le risposte in ordine; ogni motivazione di classe X cita fonti
  contrarie di grado 3 o più; la storia del registro delle premesse mostra ogni classe fissata prima
  delle sue prove, oppure la classe è dichiarata retrospettiva; la pagina elenca i teoremi che
  cambiano con la classe vicina. Meccanico dove il registro delle premesse è costruito da uno script
  che controlla questi punti.

### 2.8 Graduare le prove di ogni premessa di fatto (G)

- **Regola.** Ogni premessa `[fact]` riceve un grado di prova da 0 a 4, sull'insieme delle prove
  effettivamente lette per essa, quelle del registro (regola 2.3) come quelle aggiunte da chi fa
  l'analisi (regola 2.6):
  - 0 nessuna: nessuna fonte, oppure una fonte nominata ma non letta;
  - 1 detto: un sentito dire, un aneddoto, una testimonianza, "ricerche" senza uno studio nominato;
  - 2 singola: un solo studio o insieme di dati letto alla fonte primaria e non replicato, per quanto
    sia citato; più esperimenti di uno stesso gruppo contano come uno;
  - 3 replicata: due o più studi indipendenti che convergono, oppure uno studio e una sua
    replicazione indipendente;
  - 4 corpus: una revisione sistematica, oppure tre o più studi indipendenti con due o più metodi che
    convergono, con una ricerca registrata di prove contrarie.

  Indipendenti significa senza autori in comune e senza dati in comune. Il grado scende di uno quando
  le prove hanno misurato un'altra popolazione o un altro esito rispetto a quelli dell'affermazione,
  e di uno quando una fonte di grado pari la contraddice; non scende mai sotto 0. Il grado di un
  teorema è il grado più basso fra le sue premesse di fatto. Il registro di ogni fonte conserva il
  tipo, il gruppo, l'insieme di dati, se replica un'altra fonte e come è stata letta (per intero,
  solo l'abstract, non letta). Lo stato nel registro (regola 2.3) non cambia con il grado. Un grado
  misura le prove lette, non la verità dell'affermazione, e non è una probabilità.
- **Perché.** Una premessa sostenuta da un sentito dire e una premessa sostenuta da più studi
  indipendenti che convergono avevano entrambe lo stato "fonte indicata", e un unico studio molto
  citato che nessuno aveva replicato si leggeva come una questione chiusa. La scala segue l'approccio
  GRADE alla certezza delle prove, i livelli di prova dell'Oxford CEBM (2011), le indicazioni
  dell'IPCC su prove e accordo (AR5) e la classificazione Admiralty delle fonti e delle informazioni.
- **Esempio.** `cost_grew`: nessuna fonte indicata nel registro (unità 6), grado 0 dal registro;
  un'indagine sulle piccole imprese di un solo paese, aggiunta da chi fa l'analisi e letta alla fonte
  primaria, è un solo studio (2) su un'altra popolazione rispetto a quella dell'affermazione (tutte
  le imprese), quindi la premessa ha grado 1. "Me l'ha detto un amico" è grado 1; dieci articoli di
  uno stesso gruppo su uno stesso insieme di dati sono grado 2.
- **Controllo.** Scritto: ogni premessa `[fact]` di un teorema citato ha un grado; ogni fonte
  contata ha registrati tipo, gruppo, insieme di dati, replicazione e lettura; il grado di ogni
  teorema è il più basso delle sue premesse di fatto. Previsto (meccanico): gradi calcolati dal
  registro delle fonti e confrontati con la pagina.

### 2.9 Dichiarare il livello di ricerca (G)

- **Regola.** La riga di stato della pagina dichiara fin dove sono state cercate le fonti, su uno di
  quattro livelli:
  - 0 solo il testo: nessuna fonte è stata cercata;
  - 1 fonti citate controllate: ogni fonte che un'unità indica è stata aperta nella sua sede
    primaria;
  - 2 ricerca delimitata: una ricerca con un limite dichiarato (tempo, banche dati, numero di
    risultati), registrata per ogni premessa di fatto come cercata o non cercata;
  - 3 ricerca completa: ogni premessa di fatto cercata fino a un punto di arresto dichiarato, le sue
    fonti lette per intero, e ne sono valutate l'indipendenza, la convergenza, la replicazione e le
    prove contrarie (regola 2.8).

  Un livello conta solo quando vale per ogni premessa di fatto dei teoremi citati; altrimenti la
  pagina riporta il livello più basso che vale, e il numero delle premesse che raggiungono quello più
  alto. Una fonte mancante si descrive con ciò che è stato fatto, con una di queste formule:
  "nessuna fonte indicata" (il registro, regola 2.3), "non cercata" (livello 0 o 1, oppure una
  premessa lasciata fuori dalla ricerca), "cercata entro il limite, nessuna trovata" (livello 2),
  "cercata in modo completo, nessuna trovata" (livello 3); mai "non esiste alcuna fonte". Il livello
  di ricerca non è la profondità del README, che si misura per riga: sono due misure separate.
- **Perché.** Le analisi andavano dalla sola lettura del testo a una ricerca completa delle fonti, e
  nulla nella pagina diceva quale; "nessuna fonte indicata" si leggeva come "non esiste alcuna
  fonte".
- **Esempio.** "Livello di ricerca: 1 (livello 2 per 7 premesse di fatto su 16; limite: due banche
  dati, i primi 50 risultati di ciascuna)." "`cost_grew`: nessuna fonte indicata; cercata entro il
  limite, nessuna trovata."
- **Controllo.** Scritto: la riga di stato dichiara il livello, con il conteggio dove serve; ai
  livelli 2 e 3 ogni premessa di fatto è registrata come cercata o no; nessuna frase dice che una
  fonte non esiste.

### 2.10 Leggere gli originali; cercare negli archivi aperti prima di dire che una fonte manca (G)

- **Regola.** Quando il testo analizzato, o un verdetto con cui la pagina si confronta, viene da un
  testo precedente (un manoscritto, una prima versione, l'articolo che ha formulato un'obiezione),
  la pagina legge quel testo, non solo gli articoli che lo riportano. Prima di dire che una fonte
  non è stata ottenuta, chi fa l'analisi cerca una copia aperta almeno: nella copia ad accesso
  aperto dell'editore; negli archivi istituzionali (trovati dal DOI in un indice dell'accesso
  aperto); nei server di preprint; nella pagina dell'autore; su archive.org, sia fra i testi sia fra
  le copie salvate di una pagina che oggi rifiuta l'accesso automatico. Una fonte che resta mancante
  è nominata nella riga della fonte con ciò che si è tentato, e ogni affermazione che poggia solo su
  un resoconto di essa lo dice ("riportato da ..."). Una copia che richiede un accesso o un prestito
  non è aperta da chi fa l'analisi: la pagina la nomina come ottenibile in quel modo.
- **Perché.** Una pagina su un argomento classico citava il manoscritto originale, l'obiezione e la
  prima variante solo attraverso due articoli successivi. Gli originali erano in archivi aperti;
  letti, hanno anticipato di vent'anni la data di un rilievo, corretto un'attribuzione e mostrato che
  l'autore aveva scritto la condizione contesa in un appunto precedente.
- **Esempio.** "Fonte: il manoscritto del 1970 (opere complete, volume III) e la variante (come
  trascritta nel libro del 2004), analizzati per intero. Non ottenuto, riportato attraverso altri:
  l'articolo del 1987 (solo in prestito)."
- **Controllo.** Scritto: ogni fonte a cui la pagina attribuisce un'affermazione è stata aperta,
  oppure è nominata come non ottenuta con ciò che si è tentato; nessuna affermazione poggia sul
  riassunto di una fonte che un archivio aperto contiene.

### 2.11 Cercare ogni citazione nella sua fonte, e leggere fino alla fine della frase (G)

- **Regola.** Ogni citazione, nella pagina e nei commenti degli snippet, è cercata parola per parola
  nella fonte che indica. Chi fa l'analisi legge fino alla fine della frase della fonte. Quando la
  fonte prosegue con "ma", "se", "solo", "salvo" o una parola simile, la pagina cita anche quella
  parte, oppure dice accanto alla citazione che cosa è stato lasciato fuori. Lo stesso vale per ciò
  che nella frase precede la citazione: una negazione o una condizione ("è falso che", "non", "se",
  "salvo che") va citata o detta. La fonte è indicata accanto alla citazione. Le virgolette servono per le
  parole di una fonte, per una parola menzionata, per una glossa o un termine della pagina e per un
  titolo; una parafrasi di una fonte non le porta.
- **Perché.** Revisioni indipendenti di pagine nuove hanno trovato citazioni interrotte prima di una
  condizione e parole che non erano della fonte. Lean non vede né le une né le altre: la
  dimostrazione resta valida.
- **Esempio.** Hayek scrive che gli aggiustamenti del sistema dei prezzi "probabilmente non sono mai 'perfetti'
  nel senso in cui l'economista li concepisce nella sua analisi dell'equilibrio". Interrotta a "perfetti",
  sembra dire che non lo sono secondo alcun criterio.
- **Controllo.** Meccanico sui temi segnati `quotes` in `topics.tsv`: `verify.sh` fallisce su una
  citazione senza riga in `tools/quotes.tsv`; `tools/quotes.py --fetch` scarica le fonti, trova le
  parole e stampa ciò che nella frase le precede e le segue. Il registro contiene impronte (hash), mai
  il testo di una fonte. `tools/source-copies.tsv` registra quale copia di ogni fonte è stata letta, così una lettura
  successiva può spesso distinguere una fonte cambiata da una lettura cambiata ([ADR 0010](adr/0010-source-copies.it.md)). Un taglio, una negazione o una condizione prima della citazione, e una fonte che
  non è fra quelle indicate accanto, richiedono ciascuno un motivo nel registro. Due etichette tolgono un
  testo dalla ricerca: "translation" (traduzione), solo in una pagina italiana e con il testo inglese che
  traduce; e "not a quotation" (non è una citazione), con un motivo che nessun altro testo della pagina ha.
  `--fetch` cerca anche le parole di questi testi, e stampa quelli che una fonte della pagina contiene,
  perché una persona li legga.
- **Limiti del controllo.** Confronta le parole, non la punteggiatura, le maiuscole o gli accenti, e non
  vede se una citazione è leale, se una traduzione è giusta o se un motivo è vero. "Indicata accanto" è
  inteso in senso largo: gli id e gli autori nominati nel paragrafo o, se non ce ne sono, nell'ultimo che
  ne ha. Le parole che contano come negazione o condizione sono un elenco nello strumento. Non legge un
  testo tra virgolette semplici, in un blocco senza virgolette, tra apici inversi o in un blocco di codice.
  Un motivo dato per una fonte vale per ogni ricorrenza delle stesse parole nella pagina. I segni non sono
  confrontati: "-5" e "5" risultano uguali.
  Una riga "not found" (non trovata), "not fetched" (non scaricata) o "unreadable" (illeggibile) non è un
  controllo superato, e non lo è nemmeno un'etichetta.

### 2.12 Indicare la fonte di una premessa nel suo commento, in una forma che un programma sa leggere (G)

- **Regola.** Il commento di ogni premessa si apre con la sua etichetta e dà, fra parentesi, l'id della fonte con
  accanto il passo: "(Enquiry 4.16, F0190)". Dice di chi è la tesi ("Hume's premise", premessa di Hume), e lo dice
  quando il testo letto la riferisce soltanto ("as Lange reports it", come la riferisce Lange). RECONSTRUCTED apre
  il commento quando l'intera premessa è nostra, e sta accanto alla clausola quando lo è solo una clausola. Una
  fonte che non afferma la premessa può essere nominata, dicendolo. Dopo una modifica,
  `python3 tools/sources.py --write` rifà la scheda, e chi fa l'analisi legge la differenza.
- **Perché.** Con la fonte in prosa libera nessuno può chiedere quali premesse poggiano su un documento, né quali
  non poggiano su alcuno.
- **Esempio.** `onlyMarket [Mises's premise, as Lange reports it]: ... (Lange 1938, pages 61-62, F0197)` è
  registrata come attribuita da una fonte a un'altra, non come affermata da Mises.
- **Controllo.** Meccanico sui temi segnati `sources` in `topics.tsv`: `verify.sh` fallisce su un id di fonte
  sconosciuto, su una premessa senza scheda e su un commento diverso dalla sua scheda. Limiti: ripete il commento, e
  non vede se il commento legge bene la fonte ([ADR 0005](adr/0005-sources-as-data.it.md)).

## 3. Formalizzare

### 3.1 Un solo schema di codici per analisi (G)

- **Regola.** Un'analisi usa un solo schema di codici: un prefisso, numerato nell'ordine della
  pagina, seguito da un nome descrittivo (forma della casa `N2_delay_too_long`). Nessun prefisso usa
  una lettera che significa già qualcosa nei documenti che il lettore della pagina vedrà (le
  lettere degli id del README, i vecchi codici di `ids.tsv`, le lettere di ambito di questa guida).
  I nomi Lean pubblicati non cambiano mai: una vecchia collisione riceve una riga nella legenda
  della regola 4.1, non una rinomina.
- **Perché.** Un codice aveva due significati nello stesso insieme di pagine, e un lettore non
  poteva capire quale intendesse una frase.
- **Esempio.** Un'analisi usa da `Q1_...` a `Q9_...` per i suoi teoremi e "Posizione 1..3" per le sue
  posizioni; non usa `P`, che il README riserva alle premesse.
- **Controllo.** In parte meccanico: `python3 tools/ids.py check` respinge un vecchio codice
  duplicato in `ids.tsv`. Previsto (meccanico): una tabella dei codici per ogni analisi, controllata
  contro `ids.tsv` per l'unicità. Scritto fino ad allora.

### 3.2 Solo le cinque parole del verdetto (G)

- **Regola.** Un verdetto è una delle cinque parole del README: VALID, INVALID, INCONSISTENT,
  CONSISTENT, CONDITIONAL (nelle pagine italiane VALIDO, INVALIDO, INCONSISTENTE, CONSISTENTE,
  CONDIZIONALE). Un controesempio è ciò che Lean produce per INVALID, non un verdetto.
- **Perché.** Una sesta parola ("controesempio", "debole", "in parte valido") non ha una definizione
  che il lettore possa consultare, e nasconde quale delle cinque vale.
- **Esempio.** "INVALIDO (controesempio `Q4_without_cost_countermodel`)", non "CONTROESEMPIO".
- **Controllo.** Meccanico per le righe pubblicate: `tools/claims.py rows` (eseguito da
  `verify.sh`) richiede una parola di verdetto in ogni cella del verdetto, le stesse nelle due
  lingue.

### 3.3 Chiedere se le premesse possono stare insieme, e che cosa fa ciascuna (G)

- **Regola.** Per ogni teorema citato come VALIDO o INCONSISTENTE chi analizza legge le risposte di
  `tools/Ablation.lean`: se tutte le premesse hanno insieme un modello e, per ogni premessa, se la
  conclusione può mancare senza di essa. Una pagina dice necessaria una premessa solo quando lo mostra un
  modello verificato (NEEDED, o un modello scritto a mano nello snippet, che Lean verifica anch'esso), e
  non usata solo quando la conclusione è dimostrata senza (IDLE). UNKNOWN e
  OUT OF REACH si scrivono così, o non si menzionano: non sono una forma più debole di NEEDED. Un VALIDO
  le cui premesse si contraddicono lo dice accanto al verdetto, a meno che non sia proprio il suo tema.
- **Perché.** Da premesse che si contraddicono segue qualunque cosa, quindi un VALIDO simile è vuoto. E
  un controllo che fallisce quando si toglie una premessa mostra solo che questa dimostrazione la usa;
  un'altra potrebbe non usarla.
- **Esempio.** Nella P11 di Spinoza (`spinoza_p11`) l'assioma 7 è IDLE: la conclusione è dimostrata senza.
  Nella P7 il principio di ragion sufficiente è NEEDED: un modello ha le altre premesse e non la P7.
- **Verifica.** Meccanica: la CI esegue lo strumento e fallisce quando `tools/ablation-report.tsv` o
  [`PREMISES.it.md`](PREMISES.it.md) differiscono da ciò che dà la libreria. Ogni risposta NEEDED, IDLE o
  TOGETHER ha una dimostrazione accettata dal kernel di Lean. I teoremi di ogni riga sono elencati in
  `tools/ablation.tsv`, a mano; `tools/test_ablation.py` controlla che non manchi nessuna riga. Limiti:
  solo modelli piccoli, e nessun quantificatore su tutti i numeri
  ([ADR 0004](adr/0004-premise-ablation.it.md)).

### 3.4 Dire di chi è il passo quando una conclusione non segue (G)

- **Regola.** Per ogni teorema citato come INVALIDO chi analizza riapre il brano e si pone tre domande, in
  quest'ordine; il primo sì è il valore registrato in `tools/steps.tsv`.
  (1) Nei brani letti, il testo trae questa conclusione da queste premesse, senza dichiararne altre?
  `text`; nel dubbio, non questo valore. (2) È il testo stesso a dire che queste premesse non danno la
  conclusione? `pointed`; dove lo dice con altre parole, la nota comincia con "Lettura nostra".
  (3) Altrimenti `ours`: nessun testo letto enuncia il passo in questa forma. La scheda dà anche il
  brano, il passo in parole semplici e, dove la riga ne ha uno, il teorema in cui la conclusione segue
  una volta aggiunta una premessa. Le frasi parlano del passo, e non giudicano mai il suo autore.
- **Perché.** INVALIDO accanto al nome di un autore veniva letto come un rilievo sull'autore, anche dove
  era stato l'autore a segnalare la lacuna.
- **Esempio.** La riga sul paragrafo di Hume su "è" e "deve" (A0149) si apre con INVALIDO. Il valore è
  `pointed`: Hume dice che del passo si dovrebbe dare una ragione. La conclusione segue in
  `IO1_with_bridge`, una volta aggiunta la premessa `bridge`.
- **Controllo.** Meccanico per la forma: `tools/steps.py` (eseguito da `verify.sh`) si ferma su una riga che
  si apre con INVALIDO e non ha una scheda, e su una pagina [`STEPS.it.md`](STEPS.it.md) diversa dalla
  tabella. Le risposte alle tre domande le dà una persona che legge: nessun programma le controlla
  ([ADR 0009](adr/0009-whose-step.it.md)).

## 4. Presentare

### 4.1 Aprire con "Come leggere questa pagina" (G)

- **Regola.** La pagina si apre con una sezione "Come leggere questa pagina" che spiega ogni
  famiglia di codici, ogni etichetta, ogni parola del verdetto, che cosa indica un numero da solo
  (regola 1.2), ogni nome scritto in carattere di codice, ogni colore e lettera di pseudonimo che la
  pagina usa (regole 1.3, 4.8), ogni marca e il numero che accompagna `*` o `=` (regola 4.9), le
  classi delle affermazioni con i loro gradi richiesti (regola 2.7), la scala del grado di prova
  (regola 2.8) e il livello di ricerca (regola 2.9).
- **Perché.** Un lettore che incontra `Q3_cost_grew`, `[fact]` e VALIDO nel primo paragrafo senza
  una chiave li legge tirando a indovinare.
- **Esempio.** "`Q1`...`Q9`: i teoremi di questa pagina, nell'ordine della pagina. Posizione N: una
  linea di ragionamento, non una persona. Un numero da solo (12) è un'unità del registro. `*1/2`:
  una premessa di fatto ha prove di grado 1 dove quel tipo di affermazione ne richiede 2 (scala
  0-4). Trovato / richiesto; non è una probabilità."
- **Controllo.** Scritto. Previsto (meccanico): la legenda generata dalla tabella dei codici della
  regola 3.1.

### 4.2 VALIDO non vuol dire VERO (G)

- **Regola.** La legenda ha una riga che dice che VALIDO significa "segue dalle premesse", non
  "vero". Ogni riga di verdetto, per tutti i teoremi allo stesso modo, dice su che cosa si reggono
  le sue premesse, nei termini della regola 2.3.
- **Perché.** VALIDO accanto a un fatto senza fonte indicata si legge come vero; e qualificare il
  verdetto di un solo teorema mette nel mirino una sola posizione.
- **Esempio.** "VALIDO, ma si regge su un fatto senza fonte indicata (`cost_grew`)." "VALIDO; le
  sue premesse sono una definizione e una premessa morale, nessun fatto."
- **Controllo.** In parte meccanico: `verify.sh` richiede un qualificatore dopo ogni parola di
  verdetto di una riga pubblicata (non legge che cosa dice il qualificatore). Previsto
  (meccanico): righe di verdetto generate dal registro delle premesse della regola 2.3 e
  confrontate con la pagina.

### 4.3 Cinque campi per teorema, in parole (G)

- **Regola.** Ogni teorema riceve, in parole semplici: (1) il verdetto e ciò su cui si regge
  (regola 4.2); (2) la domanda a cui risponde; (3) l'argomento, premessa per premessa, con i numeri
  delle unità; (4) che cosa mostra; (5) che cosa resta aperto.
- **Perché.** La sola riga del verdetto non dice che cosa è in gioco, né che cosa il verdetto lascia
  indeciso.
- **Esempio.** "Domanda: l'argomento del costo ha bisogno di una cifra? Argomento: le unità 6 e 9
  danno le premesse `cost_grew` e `cost_matters`... Mostra: la conclusione segue solo con
  `cost_grew`. Aperto: se `cost_grew` sia vera; nessuna unità indica una fonte."
- **Controllo.** Scritto: i cinque campi sono presenti per ogni teorema.

### 4.4 Scrivere per ogni lettore (G)

- **Regola.** La pagina non si rivolge a nessuno in particolare, nemmeno a chi ha chiesto l'analisi.
  I punti aperti interni (cose da fare, dubbi di chi fa l'analisi, domande per il committente) vanno
  in un file interno separato, che non viene pubblicato.
- **Perché.** Una pagina scritta per un lettore si legge come un consiglio a una parte, e le note
  interne in una pagina pubblica mescolano l'analisi con la sua lavorazione.
- **Esempio.** "Potresti voler controllare l'unità 12" diventa, nel file interno, "punto aperto:
  unità 12 non ancora confrontata con l'originale".
- **Controllo.** Scritto: un revisore legge la pagina cercando frasi rivolte a un lettore.
  `tools/test_voice.py` respinge un breve elenco di frasi di consiglio in ogni pagina.

### 4.5 Un riassunto per i partecipanti (D)

- **Regola.** Un riassunto scritto per il gruppo riporta i rilievi con i numeri delle unità o brevi
  citazioni, e per ogni posizione un paragrafo "a che cosa rinuncia ciascuna parte": le premesse che
  la posizione deve lasciare cadere se si accetta un rilievo contro di essa.
- **Perché.** Un riassunto che elenca solo i rilievi si legge come un punteggio; dire a che cosa
  rinuncia ciascuna parte mostra dove le parti si separano.
- **Esempio.** "La Posizione 1 rinuncia a `cost_grew` o alla conclusione dell'unità 6; la
  Posizione 2 rinuncia alla lettura dell'unità 3 come regola generale."
- **Controllo.** Scritto: una voce per ogni posizione.

### 4.6 Contare un'affermazione su un gruppo prima di scriverla (G)

- **Regola.** Un'affermazione riassuntiva su un gruppo di unità o di posizioni ("tutti quelli che
  hanno trattato X sostengono Y", "nessuna unità indica una fonte", "la maggior parte dei
  partecipanti è d'accordo") si controlla contando sul registro prima di scriverla, e la pagina
  riporta il conteggio con i numeri delle unità.
- **Perché.** Il titolo di un riassunto diceva che tutti quelli che avevano trattato un punto
  sostenevano un'unica tesi; il conteggio sul registro ha trovato un'unità che non la sosteneva.
- **Esempio.** "Cinque delle sei unità che parlano del costo (4, 6, 9, 11, 15) lo giudicano troppo
  alto; l'unità 20 no."
- **Controllo.** Scritto: ogni affermazione di questo tipo nella pagina porta il suo conteggio e i
  numeri delle sue unità.

### 4.7 Mappare ogni disaccordo (G)

- **Regola.** Per ogni coppia di posizioni in disaccordo (D: e, in una vista per partecipanti, per
  ogni coppia di partecipanti, solo su unità confermate, regola 1.5), la pagina elenca i nodi: le
  affermazioni che una parte sostiene e l'altra nega o non ha. Ogni nodo è classificato come fatto,
  definizione, morale o gusto, e la pagina dice come si potrebbe risolvere: un fatto, nominando i
  dati o lo studio che lo deciderebbero; una definizione, nominando i termini su cui le due parti
  dovrebbero accordarsi; un nodo morale si argomenta, e la pagina dice che può restare aperto; un
  nodo di gusto è una preferenza, e non c'è nulla da risolvere. Un nodo di gusto resta fuori dai
  verdetti: nessun teorema è scritto per deciderlo, la pagina non lo riporta come un punto vinto o
  perso, e una riga di verdetto le cui premesse ne comprendono uno lo nomina come preferenza
  (regola 4.2). La pagina elenca anche ciò su cui le due parti sono già d'accordo; una premessa di
  fatto che entrambe le parti accettano mentre il suo grado è sotto quello richiesto dalla sua
  classe si elenca a parte, come terreno comune non verificato, con le unità in cui ciascuna parte
  la accetta, e i verdetti della coppia la mostrano con la marca `=` (regola 4.9).
- **Perché.** Le posizioni e i rilievi non dicono su quali punti due parti si separano, né se un
  punto si possa risolvere; una preferenza trattata come un fatto riceve un verdetto che non può
  avere, e un disaccordo mostrato senza il suo terreno comune sembra più ampio di quanto sia.
- **Esempio.** "Posizione 1 e Posizione 2. Nodi: `cost_grew` (fatto: lo risolvono le cifre annuali
  del fornitore); se un modello predefinito conti come opera propria (definizione: lo risolve un
  accordo sul termine); `fair_to_charge` (morale: si argomenta, può restare aperto);
  `old_layout_nicer` (gusto: una preferenza, nulla da risolvere, in nessun verdetto). D'accordo: il
  servizio è cambiato (unità 3), e il cambiamento era stato annunciato (unità 2, 5). D'accordo, non
  verificato: `demand_fell` (classe P: richiede grado 2, ha 1; unità 4 e 13)."
- **Controllo.** Scritto: ogni coppia di posizioni in disaccordo ha una voce; ogni nodo ha un tipo,
  le sue unità e il modo in cui si potrebbe risolvere; ogni voce elenca ciò su cui c'è accordo,
  oppure dice "nulla trovato nel registro", ed elenca il terreno comune non verificato, oppure dice
  "nessuno".

### 4.8 Il colore non è mai l'unico veicolo; un verdetto ha il colore di ciò che Lean ha prodotto (G)

- **Regola.** Un significato mostrato con il colore è mostrato anche con una lettera, una parola o
  una marca: il colore di un partecipante accompagna la lettera del partecipante in ogni unità
  citata (`C-24`), lo stato di una premessa è scritto in parole (uno stile di bordo può
  affiancarlo), e il sostegno di un verdetto è la sua marca (regola 4.9). La pagina si legge allo
  stesso modo in scala di grigi e su carta, e il suo testo rispetta il rapporto di contrasto WCAG AA
  rispetto al suo fondo, registrato insieme ai colori. Ogni parola del verdetto ha il colore del tipo
  di risultato che Lean ha prodotto per essa (README, "Tipi di verdetto"): il colore nomina quel
  risultato, non la verità della conclusione (regola 4.2).

  | verdetto | che cosa ha prodotto Lean | testo e bordo | tinta | contrasto su tinta / su bianco |
  |---|---|---|---|---|
  | VALIDO | una dimostrazione | `#1d5a2c` | `#e6f1e8` | 7,1 / 8,2 |
  | INVALIDO | un controesempio | `#8a3a12` | `#f6e9df` | 6,5 / 7,8 |
  | INCONSISTENTE, CONDIZIONALE | una dimostrazione di False | `#8a1c1c` | `#f6e2e2` | 7,5 / 9,3 |
  | CONSISTENTE | un modello | `#1a4a7a` | `#e1ebf5` | 7,6 / 9,1 |
  | nessun verdetto ancora | nulla | `#4a4a4a` | `#ececea` | 7,5 / 8,9 |

  Un verdetto si mostra come un'etichetta: la parola in maiuscolo, sempre scritta, con un bordo
  pieno e angoli di 3px, senza segni di spunta né croci; il suo fondo e lo stile del bordo seguono le
  sue marche (regola 4.9). Chi parla si mostra come una pillola (`C-24`): testo scuro con un bordo
  sinistro di 4px nel colore del partecipante, così chi parla non somiglia mai a un verdetto.
- **Perché.** Un lettore che non distingue i colori, o che legge una copia stampata, perde un
  significato affidato al solo colore. I verdetti mostrati tutti su uno stesso fondo neutro
  perdevano, a colpo d'occhio, il tipo di risultato prodotto da Lean, che una precedente
  convenzione di presentazione mostrava con il colore; il colore nomina quel prodotto (una
  dimostrazione, un controesempio, una dimostrazione di False, un modello), e la riga di legenda
  della regola 4.2 continua a dire che VALIDO non vuol dire VERO. Con un deficit di visione del
  rosso e del verde le tinte di VALIDO e INVALIDO si confondono (misurato), quindi la parola, la
  marca e il bordo portano il significato e la tinta lo rafforza soltanto.
- **Esempio.** VALIDO senza marca: la parola in verde scuro su una tinta verde chiara, bordo pieno.
  INVALIDO: marrone scuro su una tinta marrone chiara. In scala di grigi i due si distinguono per la
  parola, e basta. L'unità 24 appare come `C-24`: la lettera C con un bordo sinistro nel colore di
  C; in stampa il bordo resta e la tinta cade.
- **Controllo.** Scritto: ogni verdetto ha i colori della sua riga della tabella, con la sua parola
  scritta; ogni colore ha accanto una lettera, una parola o una marca; la pagina è letta in scala di
  grigi; i rapporti di contrasto sono registrati.

### 4.9 Marcare su che cosa si regge ogni verdetto (G)

- **Regola.** Un verdetto porta marche calcolate dal registro delle premesse (regole 2.2, 2.7, 2.8),
  mai scritte a mano. Una marca segue la parola del verdetto e non è una parola del verdetto (regola
  3.2).
  - Nessuna marca: ogni premessa di fatto ha almeno il grado richiesto dalla sua classe, e nessuna
    premessa è RICOSTRUITA.
  - `*` (solo VALIDO): una premessa di fatto ha un grado sotto quello richiesto dalla sua classe. La
    marca porta il numero `g/r` della premessa con lo scarto più grande (a parità, quella con il g
    più basso): g il grado trovato, r il grado richiesto, come in VALIDO`*1/2`, in apice dove il
    mezzo lo consente. Un VALIDO senza premesse di fatto non porta numero, e la sua riga di verdetto
    dice "nessuna premessa di fatto".
  - `+` (ogni verdetto): una premessa di qualunque tipo è RICOSTRUITA.
  - `=` (solo VALIDO, nelle viste di una coppia: la mappa del disaccordo e i verdetti della coppia,
    regola 4.7): una premessa di fatto sotto il grado richiesto è terreno comune della coppia. In
    quella vista produce `=`, con lo stesso numero, al posto di `*`; per le classi G e X compaiono
    entrambe le marche (`=*`), perché l'accordo di due parti non fa valere un'accusa grave o
    un'affermazione straordinaria. Il verdetto della pagina, fuori da ogni coppia, mantiene `*`.

  `*` e `=` si applicano solo a VALIDO, perché solo VALIDO trasmette la verità delle sue premesse
  alla sua conclusione; le altre quattro parole dicono la stessa cosa che le premesse siano vere o
  no. Le marche si scrivono nell'ordine `=`, `*`, numero, `+` (VALIDO`=*0/2+`). L'etichetta della
  regola 4.8 le mostra con il bordo; ogni etichetta conserva la tinta del suo verdetto, così il colore
  si vede sempre: nessuna marca, bordo pieno; `*`, con o senza altre marche, bordo tratteggiato; `=`
  senza `*`, bordo doppio; `+` da sola, bordo punteggiato. Ogni marca ha una nota sotto il
  verdetto:
  - `*`: "Segue dalle premesse, ma una premessa di fatto ha meno prove di quante ne richiede quel
    tipo di affermazione: <nome> (classe <c>: serve grado r, ha g). La conclusione vale quanto quella
    premessa.", seguita dalla formula di ricerca della regola 2.9 per quella premessa ("non
    cercata", "cercata entro il limite, nessuna trovata", "cercata in modo completo, nessuna
    trovata");
  - `+`: "Poggia su una premessa che nessun messaggio enuncia, aggiunta dall'analista: <nomi>. Se
    chi sostiene la posizione la rifiuta, il verdetto non riguarda la sua posizione.";
  - `=`: "Poggia su una premessa che entrambe le parti accettano, non verificata: <nome> (classe
    <c>: serve grado r, ha g), accettata nelle unità <elenco di ciascuna parte>. Il verdetto vale
    dentro questo scambio, non fuori."
- **Perché.** Un VALIDO che si reggeva su un fatto con un solo sentito dire appariva uguale a un
  VALIDO che si reggeva su fatti con studi indipendenti che convergono, e una premessa aggiunta da
  chi fa l'analisi si vedeva solo nella tabella delle premesse. Due parti che accettavano entrambe un
  fatto non verificato ricevevano un verdetto giudicato con un metro che nessuna delle due applicava,
  mentre il loro accordo non verifica il fatto per nessun altro.
- **Esempio.** "VALIDO`*1/2+`. Segue dalle premesse, ma una premessa di fatto ha meno prove di quante
  ne richiede quel tipo di affermazione: `demand_fell` (classe P: serve grado 2, ha 1). La
  conclusione vale quanto quella premessa. Cercata entro il limite, nessuna trovata. Poggia su una
  premessa che nessun messaggio enuncia, aggiunta dall'analista: `price_matters`. Se chi sostiene la
  posizione la rifiuta, il verdetto non riguarda la sua posizione." Nella mappa del disaccordo fra la
  Posizione 1 e la Posizione 2, dove entrambe le parti accettano `demand_fell` (unità 4 e 13), lo
  stesso teorema è VALIDO`=1/2+`.
- **Controllo.** Scritto: ogni verdetto porta le marche che il suo registro delle premesse dà,
  ciascuna con la sua nota, e `*` e `=` con il loro numero; la legenda le spiega (regola 4.1). Una
  marca lascia invariata la parola di verdetto che `tools/claims.py rows` legge. Previsto
  (meccanico): marche calcolate dal registro delle premesse e confrontate con la pagina.

### 4.10 Un documento si apre con una copertina, poi gli aiuti alla lettura, poi l'analisi (G)

Regola. Un documento che presenta un'analisi (pagina o PDF) ha sempre la stessa impaginazione:
- la pagina 1 è la copertina: un titolo che nomina l'argomento in parole semplici e una sinossi che
  dice che cosa è stato analizzato (il testo o la discussione, la sua dimensione), che cosa il metodo
  dice e non dice (regola 4.2), i risultati principali in poche righe, e chi l'ha preparato e con
  quali strumenti (regola 1.4);
- la pagina 2 si apre con la riga di stato (regola 5.3) e la legenda (regola 4.1), poi l'analisi;
- ogni sezione principale comincia su una pagina nuova; un blocco di teorema (regola 4.3), una riga
  di tabella, la legenda e la riga di stato non si dividono mai fra due pagine; un titolo non chiude
  mai una pagina; il codice più lungo di una pagina comincia su una pagina sua e può proseguire;
- ogni etichetta di verdetto conserva il suo colore (regola 4.8) in stampa come a schermo;
- il materiale per un solo pubblico (un messaggio ai partecipanti, la sua traduzione, note interne)
  va in appendice o in un file a parte, mai prima della copertina.

Perché. Chi apre il PDF deve capire di che cosa si tratta dalla pagina 1; una pagina che si apre con
una riga di stato e una legenda sembra un frammento, e un teorema tagliato in due perde il suo
argomento.

Esempio. Copertina: "La discussione degli autori su X, formalizzata", una sinossi di sei righe e
cinque punti di risultato; pagina 2: riga di stato e legenda; sezione 1 a pagina 3.

Controllo. Meccanico: la prima sezione del documento è la copertina e contiene un titolo e una
sinossi; lo stile di stampa interrompe la pagina prima di ogni sezione principale dopo la prima e
vieta le interruzioni dentro blocchi di teorema, righe di tabella, legenda e riga di stato. Scritto:
la sinossi riporta fedelmente i risultati.

### 4.11 Dire se il testo è stato analizzato per intero, non come è stato ottenuto (G)

Regola. Il documento dichiara in una riga la completezza di ciò che è stato analizzato: "analizzato per
intero" quando ogni unità c'è ed è integra; altrimenti quali unità mancano o sono incomplete, perché, e
quali risultati ne risentono (regola 1.1). Non descrive come il testo è stato raccolto o ricostruito,
come è stata prodotta l'analisi (strumenti, file, script, giri di revisione, storia delle versioni) né i
nomi dei test interni: a chi legge servono il risultato e i suoi limiti, non l'officina.
I messaggi o i paragrafi fuori dal tema analizzato (una nota precedente su un altro argomento, i commenti
di chi fa l'analisi dopo la discussione) non fanno parte del testo: il documento non li nomina, e la riga
della fonte resta "l'intera discussione, analizzata per intero". La riga può indicare la data e
l'intervallo orario della discussione, perché chi legge ne ritrovi i messaggi nell'originale.

Perché. Una frase come "rivisto sul testo completo dei messaggi 11, 19 e 23" fa chiedere a chi legge che
cosa avessero di strano quei messaggi: è un dettaglio di lavorazione e non dice nulla dell'analisi.

Esempio. "Fonte: l'intera discussione, 48 messaggi, analizzata per intero." Oppure: "Fonte: 46 messaggi
su 48; i messaggi 8 e 41 non si sono potuti recuperare, quindi i risultati 2 e 4 valgono solo per
questo registro."

Controllo. Scritto: la riga della fonte dice "per intero" oppure nomina ciò che manca e il suo effetto;
chi rivede cerca nel testo pubblicato nomi di strumenti, di file, di test e note di revisione.

### 4.12 La mappa di un dibattito è una vista; ciò che vi dichiariamo si vede che è dichiarato (G)

- **Regola.** Un tema con più teoremi su una stessa questione può avere una mappa (`<topic>/map.tsv`, da cui `tools/map.py`
  ricava `MAP.it.md`). Chi fa l'analisi scrive una frase breve per ogni premessa e per ogni conclusione, nelle due lingue, con parole
  che ciascuna parte accetterebbe come proprie. Due righe condividono un riquadro solo quando chi fa l'analisi ha letto i due
  commenti e ritiene che enuncino la stessa premessa. Poi Lean confronta la forma dei due enunciati (`tools/SameForm.lean`): una coppia di
  forma diversa ha due riquadri, oppure la mappa dice apertamente che le forme sono diverse. La stessa forma non è un motivo per
  unire due premesse: il significato lo dichiara sempre chi fa l'analisi. Uno scontro è disegnato solo da un teorema INCONSISTENTE. Il riquadro nomina chi
  sostiene la premessa, che non è sempre chi ha scritto il testo: una premessa sostenuta da due parti porta entrambi i nomi nel
  commento, e una tesi riportata da un testo è attribuita a chi la sostiene, con il testo in cui si legge. Uno scontro dentro un solo
  autore, o con una lettura nostra, non è mostrato come un disaccordo fra due parti, e una mappa in cui nessuna premessa è attribuita
  a qualcuno non disegna parti. Quando una premessa di uno scontro non è attribuita a nessuno, la pagina dice che la mappa non nomina
  due parti, mai che nessuno è in disaccordo. Una condizione di un esempio dice di chi è l'esempio, quando il commento lo indica
  (`(McMahan's example`): non è una tesi di quell'autore, né una nostra ipotesi. Una conclusione nomina tutti coloro che ne
  sostengono le premesse e, per regola, su che cos'altro poggia; la sua frase non ripete ciò che il riquadro dice già. Una premessa è
  "messa da parte", mai "negata" o "spenta", e uno stato su cui nessuno ha posto la domanda resta NON STUDIATO. Una mappa senza
  scontri verificati dice che nulla di ciò che contiene è uno scontro, e questo non dimostra che i testi siano d'accordo. Una mappa
  troppo lunga per una sola pagina è divisa per domanda (`map-parts.tsv` accanto a `map.tsv`): ogni sezione ha per titolo una domanda, con
  parole che nessuna parte rifiuterebbe e che non suggeriscono una risposta, e ogni teorema ha la sua scheda in una sola sezione.
- **Perché.** Un disegno si legge più in fretta di una pagina e riceve più fiducia. Una linea che nessun teorema sostiene, un colore per
  una parte, o un riquadro condiviso senza dire chi lo ha dichiarato, passerebbero per cose dimostrate da Lean.
- **Esempio.** La premessa `horizon` di `N2_delay_too_long` e `hA` di `N5_horizon_inconsistent` hanno due nomi e un solo riquadro;
  `horizon` di `N2_delay_acceptable` ha lo stesso nome della prima, dice l'opposto e ha un riquadro suo: Lean trova `H < 8` contro `8 <= H`.
- **Controllo.** Meccanico per la forma: `verify.sh` fallisce su una premessa senza riga, su un riquadro con due parti, su uno scontro che non
  è un teorema INCONSISTENTE, su una risposta senza dimostrazione né modello, su una coppia di forma diversa che la mappa non
  ammette (quando il repository del tema ha `tools/same-form.tsv`) e su una pagina diversa dai suoi dati. Letto da una
  persona: se le frasi sono neutrali, se il titolo di una sezione presuppone una risposta, e se due premesse in un riquadro sono la stessa ([ADR 0007](adr/0007-debate-map.it.md)).

## 5. Rivedere

### 5.1 Chiedere a chi sostiene la posizione prima di una versione finale (G, variante T)

- **Regola.** Prima di una versione finale si chiede a chi sostiene ciascuna posizione, premessa per
  premessa, "questa è una tua premessa?". Una premessa che chi la sostiene nega viene corretta o
  marcata RICOSTRUITA, e ogni prova e ogni teorema che la usa viene eseguito di nuovo. T: quando
  l'autore del testo non è raggiungibile, la pagina mantiene "revisione umana: nessuna finora".
- **Perché.** La lettura di una premessa da parte di chi fa l'analisi è il passo che nulla di
  automatico controlla (README, Limiti); chi sostiene la posizione è chi può negarla.
- **Esempio.** Chi sostiene la Posizione 2 dice che l'unità 8 è una domanda, non un'affermazione: la
  premessa ricavata da essa viene tolta e il teorema che la usava viene ricostruito.
- **Controllo.** Meccanico una volta in uso: una revisione umana richiede una riga di prova in
  `tools/reviews.tsv` (README, "Profondità e revisione"); `tools/depth.py` la legge. Nessuna riga
  ne ha ancora una.

### 5.2 Consenso prima di pubblicare una discussione (D)

- **Regola.** Uno scambio privato si pubblica solo con il consenso dei suoi partecipanti, e le sue
  posizioni si riportano allora in parafrasi.
- **Perché.** I partecipanti scrivevano gli uni per gli altri, non per il pubblico.
- **Esempio.** Una discussione in un gruppo chiuso resta nel registro riservato; la pagina
  pubblicata riporta "la Posizione 1 sostiene che la licenza vieta la pratica", non i messaggi.
- **Controllo.** Scritto: la pagina o il file interno registra il consenso.

### 5.3 Dichiarare la versione della guida e compilare la lista di controllo (G)

- **Regola.** La pagina dichiara "Guida al metodo vN" accanto alla riga della versione di Lean e il
  suo livello di ricerca (regola 2.9) nella riga di stato, e riporta la lista di controllo del
  modello, compilata.
- **Perché.** Un lettore e un revisore successivo devono sapere secondo quali regole la pagina è
  stata scritta, e fin dove ne sono state cercate le fonti.
- **Esempio.** "Lean 4.36.0, solo il nucleo. Guida al metodo v3." "Livello di ricerca: 1 (livello 2
  per 7 premesse di fatto su 16)."
- **Controllo.** Scritto: la riga della versione, il livello di ricerca e la lista di controllo sono
  presenti.

### 5.4 Tenere aggiornato il confronto con gli altri progetti (G)

- **Regola.** Questa regola riguarda il repository, non una singola pagina. Una modifica che aggiunge o estende una funzione ne
  aggiorna la riga in [`RELATED-WORK.it.md`](RELATED-WORK.it.md) e nella pagina inglese, nello stesso commit: sì, in parte o no, da quando, un
  collegamento, e che cosa la nostra non fa. Prima di una pubblicazione si rileggono i progetti cambiati
  dopo l'ultima lettura, si correggono le frasi che non sono più vere e si aggiorna la data della lettura.
- **Perché.** Un confronto invecchia da tutte e due le parti. Chi trova una riga superata non ha motivo di fidarsi delle altre.
- **Esempio.** La mappa di un dibattito ha il collegamento alla sua ADR nella riga "Mappa degli argomenti", con la data e il
  limite "finora hanno una mappa quattro temi".
- **Controllo.** Meccanico per la forma: `tools/test_related.py` fallisce quando un'ADR non ha un collegamento nella tabella, quando i collegamenti, i progetti in grassetto, lo stato o la data
  di una riga e della sua gemella non coincidono, quando lo stato non è una delle tre parole o quando una data è nel futuro. A mano, con la
  rete: `tools/related.py --since-page` elenca i progetti da rileggere. Che una frase su un altro progetto sia
  vera si controlla solo leggendo.

## Come cambia la guida

- La guida ha una sola versione, un numero intero. Un raffinamento è un solo commit che modifica la
  regola (o ne aggiunge una), alza la versione e aggiunge una riga al registro dei raffinamenti, in
  questo file e in `METHOD.md` insieme.
- I numeri delle regole sono `fase.numero`, mai riusati e mai rinumerati; una nuova regola prende il
  numero libero successivo della sua fase; una regola ritirata conserva il suo numero con le parole
  "ritirata nella vN". Niente codici a lettere.
- Un ADR in `docs/adr/` si scrive solo quando un raffinamento cambia un contratto del repository: il
  vocabolario dei verdetti, i criteri di profondità, o ciò che un controllo accetta.
- Un raffinamento non riscrive le pagine scritte prima di esso. Una pagina si corregge quando una
  violazione inganna il suo lettore; il registro dice, per ogni raffinamento, se si applica alle
  pagine già scritte.
- La guida non cita le frasi che `tools/test_voice.py` respinge: farebbe fallire quel test.

## Registro dei raffinamenti

| versione | data | occasione | regole | motivazione | si applica alle pagine già scritte |
|---|---|---|---|---|---|
| 1 | 2026-12-09 | la prima lettura di una discussione veniva da un'esportazione che troncava alcuni messaggi; i messaggi interi dicevano altro | 1.1 | i rilievi si scrivono sul registro intero, oppure dicono che valgono in questo registro | no |
| 1 | 2026-12-09 | il registro di una discussione riportava i nomi dei partecipanti | 1.3 | si giudicano le posizioni, non le persone; gli pseudonimi restano riservati | no |
| 1 | 2026-12-09 | un rilievo di fallacia contro una posizione è stato ritirato dopo aver letto l'ordine dei messaggi e la portata di ciascuno | 2.5 | ogni prova sul registro su ogni posizione, risultati con i numeri delle unità, nessuna etichetta di fallacia su una persona | no |
| 1 | 2026-12-10 | un lettore ha preso il codice di una posizione per una persona, e un codice a lettera aveva due significati | 2.1, 3.1, 4.1 | posizioni scritte "Posizione N"; un solo schema di codici per analisi; una legenda apre la pagina | no: una vecchia collisione riceve una riga di legenda, non una rinomina |
| 1 | 2026-12-10 | una bozza di pagina si rivolgeva a chi l'aveva chiesta e conteneva punti aperti interni | 4.4 | la pagina è scritta per ogni lettore; i punti interni vanno in un file interno | no |
| 1 | 2026-12-10 | VALIDO accanto a un fatto senza fonte indicata si leggeva come vero, e solo il verdetto di una posizione era qualificato | 2.3, 4.2 | ogni riga di verdetto dice su che cosa si reggono le sue premesse, per tutti i teoremi allo stesso modo | solo dove un verdetto nudo inganna |
| 1 | 2026-12-10 | la sola riga del verdetto non diceva di che cosa trattasse un teorema | 4.3 | cinque campi per teorema, in parole | no |
| 1 | 2026-12-10 | il titolo di un riassunto diceva che tutti quelli che avevano trattato un punto sostenevano un'unica tesi; un conteggio sul registro ha trovato un'eccezione | 4.6 | le affermazioni su un gruppo si contano prima di scriverle | no |
| 1 | 2026-12-10 | prima versione della guida: le regole sopra raccolte per fase, con la numerazione delle unità, la dichiarazione di chi fa l'analisi, le etichette, le due letture, le parole del verdetto, il riassunto, la revisione da parte di chi sostiene le posizioni, il consenso e la lista di controllo | 1.2, 1.4, 2.2, 2.4, 3.2, 4.5, 5.1, 5.2, 5.3 | un solo procedimento invece di regole sparse nel README e in singole pagine | no |
| 2 | 2026-12-10 | le posizioni di una discussione erano mappate, ma le pagine non dicevano su quali punti due parti si separano, come si potrebbe risolvere ciascun punto, né se un punto fosse una questione di gusto | 4.7, 2.2 | ogni disaccordo mappato per nodi, ogni nodo classificato come fatto, definizione, morale o gusto con il modo in cui si potrebbe risolvere, e il terreno comune elencato; una nuova etichetta `[taste]`, tenuta fuori dai verdetti | no |
| 2 | 2026-12-10 | il mittente di diverse unità di un registro era stato trasportato da una vista vicina e non si poteva confermare | 1.5 | un mittente si conferma dal registro in una sola vista, oppure l'unità è marcata non risolta; un registro per unità conserva la prova | no |
| 2 | 2026-12-10 | i partecipanti a una discussione non capivano chi dicesse che cosa, né se la linea di ciascun partecipante fosse coerente | 1.3, 2.1 | una vista per partecipanti con pseudonimi e un colore per partecipante; che cosa mostra la copia per i partecipanti è una decisione registrata del committente; i risultati per partecipante sono risultati di prove, mai voti o classifiche | no |
| 2 | 2026-12-10 | sono stati proposti dei colori per distinguere a colpo d'occhio i partecipanti, e un verdetto verde si sarebbe letto come vero | 4.8, 4.1 | il colore non è mai l'unico veicolo; la pagina si legge allo stesso modo in scala di grigi e su carta; i verdetti non sono mai verdi o rossi | no |
| 2 | 2026-12-10 | studi pubblicati che riguardano fatti di una discussione sono stati trovati da chi fa l'analisi, non dai partecipanti | 2.6, 2.3 | riscontri aggiunti da chi fa l'analisi registrati con anno, sede, popolazione e lettura alla fonte primaria, mai attribuiti a un partecipante; lo stato nel registro resta separato | no |
| 3 | 2026-12-10 | i verdetti mostrati su uno stesso fondo neutro perdevano, a colpo d'occhio, il tipo di risultato prodotto da Lean, che una precedente convenzione di presentazione mostrava con il colore | 4.8, 4.1 | la clausola "mai verdi o rossi" della 4.8 è sostituita: ogni parola del verdetto ha il colore del risultato prodotto da Lean (dimostrazione, controesempio, dimostrazione di False, modello), con tinte e rapporti di contrasto registrati; il colore nomina quel risultato, non la verità (4.2 invariata); parola, marca e bordo portano il significato | no: una pagina su fondo neutro non inganna |
| 3 | 2026-12-10 | un VALIDO che si reggeva su un fatto senza fonte o con un solo sentito dire appariva uguale a uno che si reggeva su fatti ben documentati, e una premessa aggiunta da chi fa l'analisi si vedeva solo nella tabella delle premesse | 4.9, 4.1, 4.8 | marche calcolate dal registro delle premesse: `*` con il numero trovato/richiesto (solo VALIDO), `+` per una premessa RICOSTRUITA, una nota per marca, fondo e bordo per marca; una marca non è una parola del verdetto, quindi nessun ADR | solo dove un verdetto nudo inganna |
| 3 | 2026-12-10 | due parti di una discussione accettavano entrambe un fatto non verificato, e il verdetto fra loro era giudicato con un metro che nessuna delle due applicava | 4.9, 4.7 | nelle viste di una coppia, una premessa di fatto che entrambe le parti accettano sotto il grado richiesto è terreno comune: marca `=` al posto di `*` (entrambe per le classi G e X); il verdetto della pagina mantiene `*` | no |
| 3 | 2026-12-10 | una premessa sostenuta da un sentito dire e una sostenuta da più studi indipendenti che convergono avevano lo stesso stato, e un unico studio molto citato e mai replicato si leggeva come una questione chiusa | 2.8, 2.3 | un grado di prova 0-4 per premessa di fatto sulle prove lette, secondo GRADE, Oxford CEBM, IPCC e il codice Admiralty; meno uno per prove indirette o per una fonte contraria di pari grado; il teorema prende il grado più basso; lo stato nel registro resta separato | no |
| 3 | 2026-12-10 | le analisi andavano dal solo testo a una ricerca completa delle fonti senza che nulla dicesse quale, e "nessuna fonte indicata" si leggeva come "non esiste alcuna fonte" | 2.9, 5.3 | un livello di ricerca 0-3 nella riga di stato, contato solo quando vale per ogni premessa di fatto; una fonte mancante descritta con ciò che è stato fatto (non cercata, cercata e nessuna trovata), mai come inesistente | no |
| 3 | 2026-12-10 | le stesse prove bastavano per un'affermazione ordinaria ed erano troppo poche per una grave, e nessuna regola diceva di quante prove abbia bisogno ciascun tipo di affermazione | 2.7 | classi G X H P O S T con i loro gradi richiesti, poste in ordine fisso sulla formulazione prima di leggere le prove, alla cieca rispetto a chi sostiene l'affermazione, con la motivazione registrata; la negazione di un'accusa grave che ha raggiunto il grado 4 è di classe X; si elencano i teoremi sensibili alla classe vicina | no |
| 4 | 2026-12-10 | un'analisi stampata si apriva con una riga di stato e una legenda, senza titolo né sinossi, e divideva teoremi e tabelle fra due pagine | 4.10 | chi legge capisce dalla pagina 1 di che cosa tratta il documento e legge ogni argomento intero | no; pagine scritte da ora in poi |
| 5 | 2026-12-10 | una pagina diceva di essere stata "rivista sul testo completo" di tre messaggi, un dettaglio di lavorazione che faceva chiedere che cosa avessero di strano | 4.11 | chi legge riceve la completezza del registro e il suo effetto sui risultati, mai l'officina | no; pagine scritte da ora in poi |
| 6 | 2026-12-10 | una riga della fonte elencava i messaggi rimasti fuori dalla discussione e chi li aveva scritti, un dettaglio che non appartiene a nessun risultato | 4.11 | le unità fuori dal tema non fanno parte del testo e non si nominano | no; pagine scritte da ora in poi |
| 7 | 2026-12-10 | chi ha in mano la chat originale non poteva capire dove comincia e dove finisce la discussione analizzata | 4.11 | la riga della fonte può dare data e intervallo orario, nient'altro | no |
| 8 | 2026-12-10 | una pagina citava un manoscritto originale, un'obiezione e una prima variante solo attraverso articoli successivi; gli originali erano in archivi aperti e hanno cambiato una data, un'attribuzione e una questione aperta | 2.10 | leggere gli originali; cercare negli archivi aperti prima di dire che una fonte manca | solo dove una pagina attribuisce un'affermazione a una fonte che non ha aperto |
| 9 | 2026-12-22 | revisioni indipendenti di pagine nuove hanno trovato citazioni tagliate prima di una condizione e parole che non erano della fonte | 2.11 | una macchina può confrontare le parole e leggere fino alla fine di una frase; se la citazione è leale resta un giudizio del lettore | i quattro temi più recenti sono coperti; le citazioni degli altri sono contate, non controllate |
| 10 | 2026-12-22 | una revisione del controllo delle citazioni ha trovato che un'etichetta poteva nascondere una citazione sbagliata, che una negazione prima della citazione non era vista e che una fonte diversa da quella indicata passava | 2.11 | ciò che un controllo mette da parte ha bisogno di un motivo quanto ciò che segnala | i quattro temi del controllo sono stati ripercorsi; una citazione è stata completata con la condizione che apre la sua frase |
| 11 | 2026-12-22 | un controllo mostrava solo che una dimostrazione usa una premessa, e nulla chiedeva se le premesse di un VALIDO possono valere insieme | 3.3 | un modello piccolo, o una dimostrazione senza la premessa, risponde a entrambe le domande e Lean può verificarlo | ogni pagina: il rapporto copre tutte le righe; ciò che lascia UNKNOWN o OUT OF REACH resta aperto |
| 12 | 2026-12-23 | nessuno poteva chiedere quali premesse poggiano su un documento senza leggere tutti i commenti | 2.12 | i commenti lo dicono già in una forma quasi regolare; un programma può leggerli e conservare la risposta come dati | sono coperti otto temi; gli altri sono contati, non controllati |
| 13 | 2026-12-23 | chi legge non poteva vedere in un solo posto dove due parti si separano, né che cosa perde una conclusione senza una premessa | 4.12 | i teoremi e il rapporto di ablazione contengono già la risposta; un disegno non deve sembrare un verdetto né nascondere ciò che è stato dichiarato | le pagine già scritte non hanno bisogno di una mappa; se ne aggiunge una tema per tema |
| 14 | 2026-12-23 | la pagina di confronto dava per mancanti diverse cose già costruite, e alcuni progetti erano cambiati dopo la lettura | 5.4 | ciò che invecchia in silenzio ha bisogno di un momento in cui lo si guarda, e di una forma che un programma possa controllare | non riguarda le pagine di analisi; la pagina di confronto è stata riscritta per funzione |
| 15 | 2026-12-23 | due premesse contate come una sola erano confrontate solo a occhio | 4.12 | Lean può confrontare la forma di due enunciati, e una coppia con un valore al posto di una variabile, o con il segno opposto, a occhio sembra uguale; il significato resta dichiarato da noi | di una mappa già scritta vanno riscritte le pagine; dicono che la forma non è verificata, finché il suo repository non aggiunge `tools/same-form.tsv` |
| 16 | 2026-12-23 | una mappa dava a una sola parte una premessa sostenuta da entrambe, di una tesi riportata diceva solo che era attribuita, e mostrava uno scontro dentro un solo autore come due parti che si separano | 4.12 | chi legge prende il nome nel riquadro per chi sostiene la premessa, e il titolo per un disaccordo; un dibattito in cui nessuna premessa è attribuita a qualcuno non ha parti da disegnare | di una mappa già scritta vanno riscritte le pagine; il testo cambia dove c'è uno di questi casi |
| 17 | 2026-12-23 | una mappa diceva che un punto non era un disaccordo quando soltanto non aveva attribuito a nessuno una premessa, nominava un solo autore per una conclusione che usava anche una premessa nostra e un esempio di un altro autore, e non poteva dire di chi è l'esempio a cui appartiene una condizione | 4.12 | ciò che la mappa non attribuisce è un limite della mappa, non un fatto sugli autori; chi legge prende i nomi sopra una conclusione per tutti quelli su cui poggia | di una mappa già scritta vanno riscritte le pagine; il testo cambia dove uno scontro ha una premessa non attribuita a nessuno, dove una conclusione poggia su altro oltre alle premesse di chi è nominato, o dove un commento nomina un esempio |
| 18 | 2026-12-23 | un caso posto per un teorema, senza alcun testo nominato, era etichettato come un fatto e si leggeva come una tesi nostra; una mappa senza scontri verificati aveva una sezione su dove le parti si separano; una riga contava come provvista di fonti mentre la sua stessa scheda diceva che un fatto non ne ha | 2.2, 4.12 | ciò che pone soltanto il caso non è una tesi di nessuno; una sezione vuota suggerisce un disaccordo che nulla nella pagina sostiene; un repository non può dire due cose della stessa premessa | di una mappa già scritta vanno riscritte le pagine; una riga con un fatto così passa a profondità 1 finché non si trova la fonte o non si dichiara la condizione |
| 19 | 2026-12-23 | la mappa di un tema con 40 teoremi era una sola pagina di oltre 1700 righe, che nessuno legge per intero | 4.12 | chi legge arriva con una domanda, e una pagina dedicata a quella si legge da sola; un titolo che presuppone una risposta prenderebbe posizione prima della prima premessa | una mappa già scritta può restare su una pagina: senza il file delle sezioni non cambia nulla |
| 20 | 2026-12-24 | un verdetto INVALIDO stava accanto al nome di un autore che aveva indicato lui stesso la lacuna, e accanto a forme che nessun testo enuncia | 3.4 | INVALIDO si dice di una forma, e chi leggeva lo prendeva per un rilievo sull'autore | sì per le nove righe che si aprono con INVALIDO; gli altri teoremi INVALIDI sono contati nella pagina, e non ancora registrati |
| 21 | 2026-12-25 | il registro delle citazioni aveva la data di una ricerca e non la copia della fonte che era stata letta (segnalato dall'autore di un altro progetto) | 2.11 | quando un esito cambia, chi legge deve sapere se è cambiata la fonte o la nostra lettura | le fonti dei quattro temi coperti sono state rilette e le loro copie registrate; nessuna citazione è cambiata |
