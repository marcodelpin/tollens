[English](README.md) | **Italiano**

# Il dibattito sul calcolo socialista - Mises, Taylor, Lange, Hayek

Stato dell'analisi: profondità 3: 3 righe, 2: 1 (criteri soddisfatti singolarmente, su 4 righe: fonte per ogni premessa 4, obiezioni e repliche 3, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Un dominio di Tollens (vedi `README.it.md` nella radice per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/Calculation/Debate.lean`, un blocco per riga
(A0160-A0163); ogni riga ha uno snippet autonomo `calculation/snippets/<id>.lean` e un controllo negativo
`calculation/controls/<id>_control.lean`.

Solo Lean 4 core (versione fissata in `lean-toolchain`). Guida al metodo v8. Livello di ricerca: 1 (ogni fonte qui
sotto è stata aperta). Passi analizzati: Mises 1920, l'Introduzione, le sezioni 1 e 2, l'inizio della sezione 3 (fino a pagina 115) e
la Conclusione; Hayek 1945, per intero; Lange, pagine 59-90 della ristampa del 1938; Taylor, pagine 48-54 dello stesso volume. Di Barone (pagine 287-289) e di
Hayek 1935 (pagine 207-209) sono state lette soltanto le pagine indicate. Le citazioni sono tradotte per questa pagina; le parole
dei testi letti sono nella pagina inglese.

Un'economia i cui mezzi di produzione sono proprietà comune può calcolare, cioè confrontare i modi di usare le proprie risorse? Mises
disse nel 1920 di no, perché per quei mezzi non ha prezzi di mercato. Taylor descrisse nel 1929 come le autorità di uno Stato socialista
possano trovare le valutazioni giuste per tentativi ed errori. Lange rispose a Mises nel 1936-37 che i prezzi di cui il calcolo ha bisogno non sono soltanto quelli di
mercato, e riprese il metodo di Taylor. Hayek scrisse nel 1945 che la conoscenza in gioco non può essere data a una sola mente. Il suo articolo (A0161) è
posteriore ai testi riportati da A0162 e A0163: né Taylor né Lange, quindi, rispondono a esso. Questa pagina espone che cosa assume ogni argomento
e dove le parti si dividono. Un verdetto dice che cosa segue da quali premesse; non dice mai chi ha ragione, e
nulla qui è un giudizio sul socialismo o sui mercati. Mises scrive del proprio risultato che "non può, naturalmente, essere usato come argomento né a favore né
contro il socialismo" (pagina 130). Ciò che è accaduto dopo il dibattito non è usato come argomento.

## La mappa

[MAP.it.md](MAP.it.md) disegna le premesse e le conclusioni riportate sotto: dove i testi si separano, una scheda per ogni
teorema, e che cosa accade a ogni conclusione quando una premessa è messa da parte. Una premessa messa da parte non è
ammessa; non si dice che sia falsa. La mappa non dà alcun verdetto sul socialismo, sui mercati o sui quattro autori. Le
etichette brevi, e la scelta di contare come una sola una premessa che compare in due teoremi, sono nostre e sono scritte in
`map.tsv`: Lean non le ha verificate.

Quattro cose da sapere per leggerla.

- Il punto 1 è il disaccordo fra Mises e Lange. Che un ordinamento socialista non abbia prezzi di mercato per i beni capitali
  non è in discussione fra loro: il riquadro li nomina entrambi e ha un bordo sottile.
- Il punto 2 non è un disaccordo fra due autori, quindi sta sotto un titolo a parte. Mette una lettura nostra, che Mises esclude, accanto allo stato statico che
  egli ammette, e mostra perché conta il limite che pone alla propria frase.
- L'argomento principale di Mises (`KC1_no_calculation`) non compare in alcun punto. La sua premessa parla di un meccanismo dei
  prezzi, quella del punto 1 di prezzi di mercato. Poiché Lange contesta proprio il senso della parola prezzo, non le abbiamo contate
  come una sola.
- L'articolo di Hayek (A0161) e i tentativi di Taylor e Lange (A0163) hanno schede e nessun punto: nessun teorema, qui, mette le
  loro premesse a confronto con quelle di un altro testo. Lange scrisse prima di quell'articolo e non gli risponde. Che chi fissa
  i prezzi debba poter avere ogni fatto rilevante è una premessa nostra, non di Hayek.

## Come leggere questa pagina

- Da `KC1` a `KC4`: i teoremi di A0160, A0161, A0162 e A0163, nell'ordine della pagina. I numeri con la F sono fonti. M, L e T con un numero sono pagine di
  Mises 1920, Lange 1938 e Taylor 1929 nei volumi indicati sotto "Fonti"; H con un numero romano è una sezione di Hayek 1945.
- VALIDO significa "segue dalle premesse", non "vero". INVALIDO significa che un controesempio rende vere le premesse e
  falsa la conclusione. INCONSISTENTE significa che le premesse insieme implicano il falso; non dice quale vada
  abbandonata. CONSISTENTE significa che un modello le rende tutte vere insieme; non dice che siano vere.
- `[Mises's premise]`, `[Hayek's premise]`, `[Lange's premise]`, `[Taylor's premise]` (premessa di Mises, di Hayek, di Lange,
  di Taylor), `[definition]` (definizione): il sostenitore o il genere di una premessa, nei commenti degli
  snippet. `[fact, stipulated]`: un fatto assunto dal caso, non affermato da questa pagina.
- RICOSTRUITA (RECONSTRUCTED nei commenti): aggiunta da questa pagina perché l'argomento segua, oppure clausola aggiunta alla
  premessa di un autore; nessuna fonte la enuncia in quelle parole. Un verdetto che poggia su una premessa simile porta il segno `+`.
- Un testimone è un modello in cui tutte le premesse di un teorema VALIDO valgono insieme, così che il
  verdetto non poggi su premesse che si contraddicono.
- "Ordinamento": un qualsiasi ordinamento concepibile di un'economia. Le premesse di A0160 parlano di tutti, e questo rende il "può" e l'"impossibile" del testo.
- "Socialista", come negli autori: i mezzi di produzione sono proprietà comune. "Prezzo di mercato": il rapporto di scambio fra due beni su
  un mercato. "Indice delle alternative": i termini a cui si può avere una cosa invece di un'altra, sia o no un prezzo di mercato.

## Gli insiemi di premesse

| id | argomento | verdetto (Lean) | premessa che decide |
|----|-----------|-----------------|---------------------|
| A0160 | Mises 1920: senza proprietà privata dei mezzi di produzione non c'è un loro mercato, senza mercato non ci sono prezzi, senza prezzi non c'è calcolo economico | VALIDO: in nessun ordinamento socialista può esserci calcolo né, dove i dati cambiano, economia razionale, segno `+` (`KC1_no_calculation`); INVALIDO senza il passo dai prezzi al calcolo (`KC1_without_pricing_link_countermodel`); INCONSISTENTE: "senza calcolo economico non può esserci economia" inteso di ogni ordinamento concepibile, una lettura che Mises stesso esclude, con lo stato statico che egli ammette come concepibile, segno `+` (`KC1_static_state`); CONSISTENTE: ciascuna di queste due da sola (`KC1_static_state_models`) | `noPricing`, "senza un meccanismo dei prezzi non c'è calcolo economico"; la risposta di A0162 riguarda questa |
| A0161 | Hayek 1945: la conoscenza rilevante è dispersa e non può essere data a una sola mente | VALIDO: nessuna singola mente può ricavare dai fatti l'uso migliore delle risorse (`KC2_no_single_mind`); INVALIDO: da lì alla tesi che nessun ufficio centrale possa arrivare a fissare i prezzi di equilibrio (`KC2_board_countermodel`); VALIDO con la premessa che a chi può fissarli possa essere dato ogni fatto rilevante, segno `+` (`KC2_no_board_with_holding`); CONSISTENTE: le premesse di Hayek senza la conclusione di Mises, e le premesse di Mises senza quella di Hayek (`KC2_apart_from_mises_models`) | `dispersed`, per una sola mente; per un ufficio che fissa i prezzi anche `settingNeedsAll`, che Hayek qui non enuncia e Lange nega |
| A0162 | Lange 1938, risposta a Mises: al calcolo serve un indice delle alternative, non un prezzo di mercato | VALIDO: la conclusione di Mises, se soltanto un mercato dà un indice (`KC3_only_market_index`); INVALIDO senza quella premessa (`KC3_wide_price_countermodel`); VALIDO: se i dati sono dati in un'economia capitalista, il problema della scelta è risolubile in una socialista, segno `+` (`KC3_soluble_as_in_capitalism`); INVALIDO senza pari conoscenza delle funzioni di produzione (`KC3_without_technique_countermodel`); INCONSISTENTE: la premessa di Mises sui prezzi con quelle di Lange sull'indice, dette di uno stesso ordinamento socialista, segno `+` (`KC3_both_sides`); CONSISTENTE: ogni insieme ottenuto togliendo una delle cinque (`KC3_one_left_out_models`) | `onlyMarket` contro `indexGiven`: se ci sia un indice delle alternative dove non c'è un mercato |
| A0163 | Taylor 1929, ripreso da Lange 1938 in risposta a Hayek 1935 e Robbins: le valutazioni giuste si trovano per tentativi ed errori | VALIDO: quando non compare né avanzo né ammanco, la valutazione è giusta (`KC4_stop_at_the_right_value`); INVALIDO se una valutazione troppo bassa non dà alcun segno (`KC4_no_sign_countermodel`); VALIDO: qualche tentativo raggiunge la valutazione giusta, se questa intanto non si sposta, segno `+` (`KC4_trials_arrive`); INVALIDO senza quella condizione: un valore che sale di un passo a ogni tentativo può non essere mai raggiunto (`KC4_moving_target_countermodel`) | `still`, la valutazione giusta resta la stessa durante i tentativi; nessuna premessa dice chi fa le correzioni |

### Le premesse in parole e le loro fonti

- **Proprietà e mercato (A0160)**: M 89 (F0195): "Sotto il socialismo tutti i mezzi di produzione sono proprietà della comunità." Da qui
  `socialism`. `ownership` è M 112: "Le relazioni di scambio fra beni di produzione possono essere stabilite soltanto sulla base della proprietà
  privata dei mezzi di produzione." Mises lo dice contro un progetto in cui i rami di un'economia socialista si pagano a vicenda.
- **Mercato, prezzi, calcolo (A0160)**: M 111: "Dove non c'è un mercato libero non c'è un meccanismo dei prezzi; senza un meccanismo dei prezzi non
  c'è calcolo economico." Le due metà sono `noMarket` e `noPricing`. Che il mercato libero di questa frase sia lo
  scambio di beni di produzione dell'altra è RICOSTRUITO; un ordinamento socialista può avere un mercato e una moneta per i beni di consumo (M 91-92).
- **Calcolo ed economia (A0160)**: M 105: "Senza calcolo economico non può esserci economia." `noEconomy` lo mantiene per gli ordinamenti i cui dati cambiano,
  perché M 109 dice: "Lo stato statico può fare a meno del calcolo economico", e "se assumiamo che la prima disposizione dell'economia socialista statica
  segua sulla base dello stato finale dell'economia concorrenziale, potremmo in ogni caso concepire un sistema di produzione
  socialista controllato razionalmente da un punto di vista economico. Ma questo è possibile solo concettualmente." È `staticCase`, sotto quella condizione; Mises aggiunge che "uno stato statico
  è impossibile nella vita reale" (M 109). `everyOrder` legge la frase di M 105 senza alcun limite. È RICOSTRUITA, ed è una lettura che Mises stesso esclude: dove il calcolo è impossibile, prosegue, non può esserci
  "nel nostro senso del termine - alcuna economia", e "in generale sarebbe impossibile parlare ancora di produzione razionale" (M 105). Mises eccettua anche le condizioni semplici,
  come quelle di una famiglia (M 102), e le "questioni banali e secondarie" (M 105).
- **Conoscenza dispersa (A0161)**: H I (F0196): i dati "non sono mai 'dati', per l'intera società, a una singola mente che possa trarne
  le implicazioni, e non possono mai esserlo". È `dispersed`. `onlyIfAll` è H VII, sui valori dei fattori di produzione: "Soltanto per una mente a cui tutti questi fatti fossero
  noti simultaneamente la risposta seguirebbe necessariamente dai fatti che le sono dati."
- **Un ufficio che fissa i prezzi (A0161)**: `settingNeedsAll` è RICOSTRUITA. Lange (F0197) nega qualcosa di vicino: "Né serve alcuna conoscenza
  delle funzioni di domanda e di offerta" (L 89). Di un ufficio centrale Hayek parla: "Non possiamo aspettarci che questo problema sia risolto comunicando prima tutta questa conoscenza a un ufficio centrale
  che, dopo averla integrata tutta, emani i suoi ordini" (H V). Quell'ufficio riceve tutta la conoscenza ed emana ordini; non è l'ufficio che fissa i prezzi, di cui parla la riga. H VII nomina Lange,
  per la statua che promette a Mises, e non descrive il suo schema.
- **Due sensi di prezzo (A0162)**: Lange accusa Mises di confondere due sensi della parola: la tesi di Mises "si basa su una confusione riguardo alla natura dei prezzi" (L 59). Le righe tengono
  distinti i due sensi, come `MarketPrice` e `Index`. L 59-60: prezzo può significare "il rapporto di scambio di due merci su un mercato", oppure "può avere il significato generalizzato di
  'termini a cui sono offerte le alternative'". `needsIndex` è L 61: "È soltanto in quest'ultimo senso che i 'prezzi' sono indispensabili per l'allocazione delle
  risorse". `noMarketPrice` è ancora L 61: "non ci sono, ovviamente, prezzi dei beni capitali nel senso di rapporti di scambio su un mercato".
- **Che cosa Lange riferisce di Mises (A0162)**: `onlyMarket` è L 61-62: "secondo lui, senza proprietà privata dei mezzi di produzione non esiste alcun indice determinato delle alternative (almeno
  nella sfera dei beni capitali)". Le parole sono di Lange. Quelle di Mises riguardano i prezzi: "non appena si rinuncia alla concezione di un prezzo in moneta liberamente stabilito per i beni di ordine
  superiore, la produzione razionale diventa del tutto impossibile" (M 104), e "è proprio nelle contrattazioni di mercato che si formano i prezzi di mercato da prendere come basi del calcolo" (M 111). Concede che
  un mezzo di produzione possa essere valutato senza un mercato, ma non in un'unità comune (M 107-108, citato sotto A0160 più avanti). La premessa è enunciata con il mercato al posto della proprietà, come L 61 permette: dal non esserci un mercato dei beni capitali,
  "argomenta il professor Mises, non c'è alcun 'indice delle alternative' disponibile nella sfera dei beni capitali."
- **I tre dati (A0162)**: L 60: "Per risolvere il problema servono tre dati", una scala di preferenze, la "conoscenza dei 'termini a cui sono offerte le alternative'" e la "conoscenza della quantità di
  risorse disponibili". "Dati questi tre, il problema della scelta è risolubile." È `threeData`. `sameData`: un'economia socialista può considerare dati il
  primo e il terzo, "almeno nella stessa misura in cui sono dati in un'economia capitalista" (L 60). `termsFromRest`: dati questi, i termini "sono determinati in ultima istanza
  dalle possibilità tecniche di trasformazione di una merce in un'altra, cioè dalle funzioni di produzione" (L 61). `sameTechnique`: gli amministratori "avranno esattamente la stessa conoscenza, o mancanza di conoscenza,
  delle funzioni di produzione che hanno gli imprenditori capitalisti" (L 61).
- **Che cosa vi si aggiunge (A0162)**: La domanda che Lange stesso pone è "se i dati al punto 2 siano accessibili agli amministratori di un'economia socialista. Il professor Mises lo nega" (L 60); il punto 2 è la conoscenza
  dei termini. La sua risposta è che i termini "sono determinati" (L 61); che a chi è dato il resto siano dati anche i termini è
  RICOSTRUITO. Lo è anche `capitalistCase`, che in un'economia capitalista i dati siano dati: Lange confronta soltanto. `indexGiven` è L 61: "sono dati
  anche in un'economia socialista". `indexEnough` è RICOSTRUITA dalla frase sui tre dati, presi per dati gli altri due. Che "risolubile" e il "calcolo"
  di Mises siano una sola questione è come la intende Lange: conclude che la "negazione della possibilità del calcolo economico in un sistema socialista va respinta" (L 62).
- **I segni di una valutazione sbagliata (A0163)**: T 53 (F0198): "una valutazione troppo alta di un fattore farebbe sì che la scorta di quel fattore mostri un avanzo alla fine del periodo
  produttivo"; "una valutazione troppo bassa di un fattore nelle tabelle causerebbe con certezza un ammanco nella scorta di quel fattore". Sono `tooHigh` e `tooLow`.
- **Le correzioni (A0163)**: T 54: le autorità "procederebbero ora ad abbassare le valutazioni che si fossero rivelate troppo alte e ad alzare quelle che si fossero rivelate troppo basse", e lo ripeterebbero "finché non comparisse né un avanzo né
  un ammanco, e allora concluderebbero a ragione che la valutazione attribuita in quel momento a un dato fattore esprime correttamente l'importanza effettiva di quel
  fattore". Lange: il prezzo "va alzato se la domanda supera l'offerta e abbassato nel caso inverso" (L 86). Il passo
  di una unità è RICOSTRUITO.
- **Una valutazione giusta che non si sposta (A0163)**: `still` è RICOSTRUITA. Taylor prende per "sostanzialmente determinata" la quantità di ogni fattore in un periodo (T 52); Lange dice che in generale "ogni successivo
  insieme di prezzi è più vicino del precedente a soddisfare la condizione oggettiva di equilibrio" (L 71, nota 20), e nomina casi in cui non
  è così.

### Testimoni

- A0160: `KC1_mises_model`, con un ordinamento di proprietà privata che calcola, uno socialista che non calcola e uno statico.
- A0161: `KC2_hayek_model`, due persone ciascuna delle quali sa ciò che l'altra non sa; soddisfa le premesse di entrambi i teoremi VALIDI.
- A0162: `KC3_only_market_index_model` e `KC3_lange_model`, uno per ciascun teorema VALIDO.
- A0163: `KC4_trials_model` soddisfa le premesse di entrambi i teoremi VALIDI.

## A che cosa risponde ogni riga

**A0160.** *Domanda*: l'impossibilità del calcolo segue dalla proprietà comune? *Argomento*: con la proprietà comune i beni di produzione non si
scambiano; ciò che non si scambia non ha prezzo; senza prezzi non c'è calcolo; senza calcolo, dove i dati cambiano, non c'è economia razionale. *Mostra*:
la conclusione segue per ogni ordinamento socialista concepibile, e non soltanto per quelli esistiti. Servono quattro anelli, e quello dai prezzi al calcolo è una tesi
su che cosa richieda calcolare, non sulla proprietà. L'ultima frase della catena ha un limite, che Mises stesso indica: presa di ogni ordinamento senza eccezioni, una lettura che egli stesso esclude,
contraddice ciò che egli dice dello stato statico. *Aperto*: se qualcosa di diverso da un prezzo di mercato possa farne le veci. Mises considera il calcolo in natura e
quello in tempo di lavoro e li respinge entrambi (M 104, M 113-115). Concede che l'amministrazione possa "calcolare il valore di qualunque mezzo di produzione calcolando le
conseguenze del suo ritiro rispetto alla soddisfazione dei bisogni", e aggiunge che "non può ridurre questo valore all'espressione uniforme di un prezzo in moneta" (M 107-108). Un indice fissato a fini contabili è la proposta di Lange.

**A0161.** *Domanda*: l'argomento di Hayek è lo stesso di Mises, e tocca un ufficio che fissa i prezzi? *Argomento*: per ricavare la risposta dai fatti servono tutti i fatti rilevanti; a nessuna mente
possono essere dati tutti. *Mostra*: nessuna singola mente può farlo. Le premesse non nominano proprietà, mercati o prezzi, e i due argomenti non si contengono a vicenda: ciascun insieme di premesse ha un modello in cui la
conclusione dell'altro è falsa. Si incontrano altrove. Anche Mises scrive che "la mente di un uomo solo - per quanto astuta, è troppo debole per cogliere l'importanza di uno solo fra gli innumerevoli beni di ordine
superiore" (M 102), e aggiunge che nessuno può formulare quei giudizi "senza l'aiuto di qualche sistema di computo"; e Hayek ricorda
la tesi di Mises sul sistema dei prezzi e le difficoltà "che alcuni trovano ancora ad accettarla" (H VII). Ciò che Hayek aggiunge è una ragione: i prezzi portano a ciascuno il poco che gli serve di ciò che sanno gli altri (H VI). *Aperto*: il passo a un ufficio che si limita a fissare
i prezzi e a correggerli. Ha bisogno di `settingNeedsAll`, o di un'altra premessa al suo posto. Hayek scrive che un pianificatore centrale "dovrà trovare un modo o l'altro perché le decisioni
che ne dipendono possano essere lasciate all''uomo sul posto'" (H IV); nello schema di Lange i dirigenti decidono quantità e metodo, e l'ufficio i prezzi. Se questo
basti a ciò che Hayek chiede, la riga non lo stabilisce.

**A0162.** *Domanda*: al calcolo servono prezzi di mercato, o soltanto un indice delle alternative? *Argomento*: per scegliere servono preferenze, risorse e i termini a cui si può avere una cosa per un'altra; i
termini dipendono dalla tecnica, e gli amministratori ne sanno quanto gli imprenditori. *Mostra*: con "prezzo" in senso largo la conclusione di A0160 ha bisogno di una premessa in più, che soltanto un mercato dia un indice; e
sulle premesse di Lange un'economia socialista può risolvere il problema se può farlo una capitalista. La sua conclusione è un confronto: rivendica
la stessa conoscenza "o mancanza di conoscenza", non che qualcuno sappia tutto. Le premesse delle due parti non possono valere tutte di uno stesso ordinamento socialista, e
quattro qualsiasi delle cinque sì. *Aperto*: che cosa ci voglia perché i termini siano dati. Lange passa dal loro essere determinati al loro essere accessibili; di un passo di questo genere, in Schumpeter, Hayek scrive che assumere
"che tutta la conoscenza sia data a una singola mente" è "eliminare il problema per assunzione" (H VII).

**A0163.** *Domanda*: le valutazioni giuste si possono trovare senza conoscerle prima? *Argomento*: una valutazione sbagliata lascia un avanzo o un ammanco; la si abbassa
dopo il primo, la si alza dopo il secondo, e ci si ferma quando non c'è né l'uno né l'altro. *Mostra*: chi si ferma lì ha la valutazione giusta, e chi continua ci arriva, senza altra conoscenza che i
due segni, se la valutazione giusta resta dov'è. Nel controesempio sale di una unità a ogni tentativo, partendo
una unità sopra la valutazione in uso: i segni ci sono tutti, le correzioni sono fatte tutte, e la valutazione giusta non è mai raggiunta, benché l'errore resti di una unità. Nessuna premessa dice chi corregge. Lange descrive lo stesso procedimento per un mercato concorrenziale (L 70-72), sicché il teorema
e il controesempio valgono per entrambi. *Aperto*: quanto in fretta cambino i dati rispetto ai tentativi, che è una questione di fatto. Hayek scrive che
"i problemi economici sorgono sempre e soltanto in conseguenza del cambiamento" (H IV), e anche del sistema dei prezzi dice che i suoi aggiustamenti "probabilmente non sono mai 'perfetti' nel senso in cui l'economista li concepisce nella sua analisi dell'equilibrio" (H VI). Lange
pensa che all'ufficio possano bastare meno tentativi che a un mercato (L 89).

**A che cosa risponde ogni replica.** Le pagine 59-62 di Lange rispondono a Mises e lo nominano; pagina 80 torna su di lui, sulla questione se i prezzi fissati da un ufficio
debbano essere arbitrari. Il resto delle pagine 62-90 risponde a Hayek e Robbins per ciò che avevano scritto nel 1935 e nel 1934, non all'articolo di Hayek del 1945, che è posteriore; è questa pagina a mettere quell'articolo accanto alla risposta, non Lange. Taylor scrisse
prima di entrambi: affronta un dubbio che si aspetta da "più di un economista" (T 51), ed è Lange a dire che il suo saggio "fornisce in sostanza la risposta all'argomento del professor
Hayek e del professor Robbins" (L 64-65).

**In linea di principio e in pratica.** Mises dice "impossibile" di ogni ordinamento socialista. Hayek nel 1935 (F0200) dice che fissare i valori a partire da dati completi "non è un'impossibilità nel senso di essere logicamente
contraddittorio", e prosegue che chi lo prende per una risposta non ha colto "la vera natura del problema": in pratica è "umanamente impraticabile e impossibile" (pagine 207-208). Lange cita la prima metà e la legge come un abbandono del "punto essenziale della
posizione del professor Mises" (L 62-63). Barone (F0199), che Lange cita per la tesi che le equazioni "devono essere risolte anche in una società socialista per tentativi ed errori" (L 64), scrive che esse "non sono risolubili *a priori*, sulla carta" (pagina 288) e che servono esperimenti su larga scala. La nota di Hayek su
di lui, nel 1945, dice che enunciare le condizioni di un'allocazione razionale è "qualcosa di completamente diverso dal sapere come si possa trovare in pratica l'allocazione delle risorse che soddisfa queste condizioni". A0162 riguarda la
prima questione, A0163 la seconda.

## Dove le due parti si dividono

- *Prezzo* (definizione): se al calcolo serva il rapporto di scambio di un mercato o un qualsiasi indice delle alternative. Si risolve soltanto accordandosi su che cosa il calcolo debba fare. Anche Hayek usa il senso
  largo: perfino una singola mente in possesso di tutti i dati avrebbe bisogno di "un indice numerico" per ogni risorsa (H V).
- *Dato* (definizione): se i dati siano dati quando determinano la risposta, o quando qualcuno li ha.
- *Segni e velocità* (fatto): se avanzo e ammanco si mostrino per ogni bene, e se le correzioni tengano il passo del cambiamento. Si risolve osservando i procedimenti all'opera; qui non è usato alcuno studio del genere.
- *In comune*: con la proprietà comune i beni capitali non hanno un prezzo di mercato; una scelta fra usi ha bisogno di qualche misura di ciò a cui si rinuncia; non ogni decisione è presa
  al centro (H V; L 75-79, sui dirigenti).

## Righe esistenti

Le righe di economia, nel repository [tollens-debates](https://github.com/marcodelpin/tollens-debates), riguardano l'euro e non hanno premesse in comune con queste.

## Che cosa Lean core non può esprimere fedelmente

- **Una valutazione alla volta.** A0163 segue un solo fattore. Le tabelle di Taylor ne contengono molti, e correggere un prezzo può spostare il valore giusto di un altro. Lange nomina casi, come quello dei raccolti, in cui
  i tentativi si avvicinano all'equilibrio "soltanto in condizioni speciali" (L 71-72, nota 20). Per questi non c'è una riga.
- **Più o meno razionale.** Calcolo ed economia razionale qui ci sono o non ci sono. Il confronto di Hayek è di grado: da quale sistema ci si possa aspettare un "uso più pieno" della conoscenza esistente (H II).
- **Conoscenza che non si può mettere in cifre.** Hayek parla di una conoscenza che "per sua natura non può entrare nelle statistiche" (H IV). La riga dice soltanto che qualche fatto rilevante non può essere dato a una mente, non perché.
- **Incentivi.** Se i dirigenti seguirebbero le regole è discusso da entrambe le parti e non è in queste righe.

## Fonti

- F0195: Mises 1920, Economic Calculation in the Socialist Commonwealth, inglese di S. Adler in Hayek (a cura di), Collectivist Economic Planning, 1935, pagine
  87-130, letto su https://archive.org/details/in.ernet.dli.2015.274950 ; l'originale tedesco non è stato letto
- F0196: Hayek 1945, The Use of Knowledge in Society, American Economic Review 35, 4, pagine 519-530, letto su
  https://www.econlib.org/library/Essays/hykKnw.html (nella copia dell'Internet Archive)
- F0197: Lange 1936-37, On the Economic Theory of Socialism, ristampato con aggiunte e alcune modifiche in Lippincott (a cura di), On the Economic Theory of Socialism, 1938, pagine 55-143,
  letto su https://archive.org/details/in.ernet.dli.2015.263328 ; la prima versione, nella Review of Economic Studies, non è stata letta
- F0198: Taylor 1929, The Guidance of Production in a Socialist State, American Economic Review 19, 1, ristampato nello stesso volume del 1938, pagine 41-54
- F0199: Barone 1908, The Ministry of Production in the Collectivist State, in inglese in Collectivist Economic Planning, 1935, pagine 245-290 (stessa copia di F0195)
- F0200: Hayek 1935, The Present State of the Debate, in Collectivist Economic Planning, 1935, pagine 201-243 (stessa copia)

Non letti, e senza verdetto: Hayek 1940, Socialist Calculation: The Competitive "Solution", la sua replica diretta a Lange, nominata nella nota di F0196; Robbins 1934, The Great Depression, noto qui attraverso la citazione di
Lange. Nelle citazioni dell'originale inglese gli spazi e i trattini di fine riga sono normalizzati e gli errori della scansione corretti.

## Lista di controllo (Guida al metodo v8, regola 5.3)

| regola | risposta |
|---|---|
| 1.1, 4.11 | sì: i passi usati sono indicati; quelli su cui poggiano le righe sono stati letti per intero |
| 1.2 | n/a: le unità sono citate per pagina o sezione dell'autore |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: testi pubblicati, nessuna discussione |
| 1.4 | in parte: nessun interesse dell'analista è stato dichiarato; formalizzazione e testo sono stati scritti con l'assistenza dell'IA |
| 2.1 | sì: ogni posizione cita l'id della sua fonte |
| 2.2, 2.3 | sì: ogni premessa ha l'etichetta, ogni premessa aggiunta è segnata RICOSTRUITA |
| 2.4 | sì: due letture di "non c'è economia" e due sensi di "prezzo", ciascuno con il suo teorema; due letture di "dato", in parole |
| 2.6 | n/a: nessuno studio è usato |
| 2.7, 2.8 | in parte: le premesse sono tesi degli autori, etichettate per sostenitore e non graduate come fatti; l'unico fatto è stipulato |
| 2.9, 2.10 | sì: livello di ricerca 1; Mises e Barone letti in traduzione inglese, Lange e Taylor nella ristampa del 1938; ciò che non è stato letto è indicato |
| 3.1, 3.2 | sì |
| 4.1, 4.2, 4.3, 4.4 | sì; i cinque campi sono dati per riga |
| 4.6 | n/a: nessun conteggio di un gruppo è affermato |
| 4.7 | sì: "Dove le due parti si dividono" |
| 4.8, 4.10 | n/a: pagina Markdown semplice, senza colori né impaginazione per la stampa |
| 4.9 | sì: segno `+` sui sei verdetti con una premessa ricostruita |
| 5.1 | revisione umana: nessuna per ora; gli autori non possono essere interpellati |
| 5.3 | sì |

## Come verificare

```
bash verify.sh                            # tutte le tabelle, fra cui quella sul calcolo
lean calculation/snippets/A0160.lean      # una riga
lake build                                # l'intera libreria, compreso Proofs/Calculation/Debate.lean
```
