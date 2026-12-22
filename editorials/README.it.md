[English](README.md) | **Italiano**

# Editoriali - due articoli opposti sul nucleare in Italia

Stato dell'analisi: profondità 3: 4 righe, 2: 1 (criteri soddisfatti singolarmente, su 5 righe: fonte per ogni premessa 5, obiezioni e repliche 4, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/Editorials/Nuclear.lean`, un blocco
per riga (A0143-A0147); ogni riga ha uno snippet autonomo `editorials/snippets/<id>.lean` e un
controllo negativo `editorials/controls/<id>_control.lean`.

Che cosa mette alla prova questo dominio: la formalizzazione dell'argomentazione pubblica
ordinaria. Due articoli d'opinione pubblicati lo stesso giorno, uno contrario e uno favorevole al
ritorno del nucleare in Italia, dopo il voto finale del Senato sulla legge delega. Ogni argomento
principale è scritto come premesse e conclusione; le premesse che gli autori lasciano implicite sono
aggiunte e marcate RICOSTRUITE. Le affermazioni empiriche sono dichiarate come premesse con il tag
`[fact]` e la fonte che l'editoriale indica, oppure "nessuna fonte indicata": Tollens non le
verifica, mostra quali conclusioni dipendono da esse. Un verdetto dice che cosa segue da quali
premesse; non dice nulla sul nucleare in sé, né su quale editoriale abbia ragione.

## Le fonti

- **F0176** (contro): Elisabetta Ambrosi, "C'è un doppio furto nel via libera definitivo del
  governo al ritorno del nucleare: di scienza e di democrazia", Il Fatto Quotidiano (sezione blog
  del sito ufficiale), 25 settembre 2026,
  https://www.ilfattoquotidiano.it/2026/09/25/nucleare-italia-governo-ddl-notizie/8517745/
- **F0177** (a favore): Cristofaro Sola, "Il nuovo nucleare? Un sì grande quanto l'Italia",
  L'Opinione delle Libertà (sezione editoriali del sito ufficiale), 25 settembre 2026,
  https://opinione.it/editoriali/2026/09/25/cristofaro-sola-nucleare-legge-delega-pichetto-smr-senato/

Entrambe le pagine erano liberamente leggibili quando questo dominio è stato scritto (9 dicembre
2026). Le citazioni sono brevi e nell'italiano originale. Gli articoli contengono altro materiale
(la politica dei partiti in F0177, la clausola sugli espropri e il deposito delle scorie in F0176)
che qui non è formalizzato.

## Numeri e scala

Gli anni sono numeri interi, contati come ritardo dalla legge del 2026. L'energia è in TWh
all'anno, numeri interi. Ogni affermazione generale è dimostrata per qualsiasi valore che soddisfi
le premesse dichiarate; i numeri specifici (391 TWh, 8 anni) sono le cifre che danno gli
editoriali, e altri numeri compaiono solo nei controesempi.

## Gli argomenti

| id | argomento | verdetti | premessa che decide |
|----|-----------|----------|---------------------|
| A0143 | F0176, democrazia: gli elettori hanno respinto il nucleare nel referendum del 2011, da allora nessun voto, la legge del 2026 lo reintroduce; dunque la legge va contro la volontà popolare. Replica tratta da F0177: l'esito del 2011 fu dettato dalla paura | VALIDO solo con la premessa aggiunta `stands` (e il ponte `against`: se il rifiuto è ancora la volontà popolare, la legge va contro di essa); INVALIDO senza `stands` (controesempio `N1_without_stands_countermodel`); VALIDO (la replica, da `fear`, `noStand` e dalla lettura `onlyIf`, `N1_reply_not_against`); INCONSISTENTE (le due letture insieme con i fatti `rejected` e `noVote` e con `fear`, `N1_readings_inconsistent`); CONSISTENTE (le due regole possono valere entrambe, in un modello in cui l'esito del 2011 non è dettato dalla paura, `N1_readings_without_fear_model`) | RICOSTRUITA, interpretativa: un rifiuto per referendum resta la volontà popolare fino a un nuovo voto popolare (`stands`); la replica lo nega per un esito dettato dalla paura (`noStand`), e richiede altre due premesse: che l'esito del 2011 sia stato dettato dalla paura (`fear`, F0177 lo dice dei referendum passati nel loro insieme) e che la legge vada contro la volontà popolare solo se il rifiuto vale ancora (`onlyIf`) |
| A0144 | Il ritardo: F0176 dice che il primo reattore arriva nel 2034-35 ed è troppo tardi per tagliare le emissioni; F0177 replica a quell'obiezione (`N2_delay_acceptable`): 2033, al massimo 2034, e otto anni passano in fretta | VALIDO solo con la premessa aggiunta (orizzonte di Ambrosi, `N2_delay_too_long`); VALIDO solo con la premessa aggiunta (orizzonte di Sola, `N2_delay_acceptable`); CONSISTENTE (le date si sovrappongono nel 2034, `N2_dates_overlap`) | RICOSTRUITA, un valore: l'orizzonte accettabile `H` di ciascun articolo per il proprio obiettivo (sotto gli 8 anni per F0176, almeno 8 per F0177; i due teoremi sono separati, quindi i due `H` non è richiesto che siano uguali); le date da sole non decidono nessuna delle due conclusioni (`N2_dates_alone_countermodel` per quella di F0176, `N2_dates_alone_countermodel_acceptable` per quella di F0177) |
| A0145 | F0176, sufficienza: le rinnovabili sono disponibili quando servono grazie agli accumuli e alle smart grid; dunque esiste un'offerta che copre la domanda senza nucleare | VALIDO solo con la premessa aggiunta `volume` (la dimostrazione non usa `available`); INVALIDO dalla sola disponibilità (controesempio `N3_availability_alone_countermodel`) | RICOSTRUITA, un fatto: l'offerta a basse emissioni non nucleare con accumuli copre l'intera domanda, confrontate come totali annui per un anno (`volume`); F0176 non indica né un anno né una cifra |
| A0146 | F0177, domanda: la domanda sale a 391 TWh nel 2035 (Terna), il solare da solo non basta; dunque serve il nucleare. È la risposta di F0177 alla posizione delle sole rinnovabili di A0145 | VALIDO con `mixShort` (RICOSTRUITA, nessuna cifra indicata; delle premesse enunciate serve solo `mixShort`); INVALIDO senza di essa (controesempio `N4_solar_short_countermodel`) | RICOSTRUITA come limite sui totali annui: l'intero mix non nucleare (solare, eolico, idroelettrico, accumuli) non copre la domanda (`mixShort`); F0177 afferma l'importanza del nucleare senza una cifra per l'intero mix, e "il solare non basta" non lo dà |
| A0147 | Dove i due articoli sono in disaccordo: le premesse su cui girano le loro conclusioni quantitative, con le premesse di confronto necessarie per contrapporle | INCONSISTENTE (sufficienza, con le premesse di confronto `sameDemand` e `sameSupply`, `N5_sufficiency_inconsistent`); INCONSISTENTE (orizzonte, solo con la premessa di confronto `sameHorizon`, `N5_horizon_inconsistent`); CONSISTENTE (due orizzonti diversi soddisfano entrambi gli articoli, `N5_two_horizons_model`); CONSISTENTE (gli input fissati per il confronto sono aperti a entrambe le parti, `N5_shared_facts_open`); VALIDO (le premesse contese decidono, `N5_disputed_premises_decide`) | un fatto (il mix non nucleare può coprire la domanda, una volta letti entrambi gli articoli come totali annui per lo stesso anno, la stessa domanda e la stessa offerta?) e un valore (il ritardo accettabile), il cui conflitto richiede la premessa che i due orizzonti siano uno solo; la lettura del referendum è in A0143, non in questi teoremi |

### Le premesse in parole e le loro fonti

- **A0143, F0176.** Esplicite: gli elettori sono stati chiamati "l'ultima volta nel 2011" e "in
  massa si sono espressi contro questa fonte di energia": due fatti, nessuna fonte indicata oltre
  l'articolo. Esplicita: la legge reintroduce il nucleare (un fatto; entrambi gli articoli riportano
  il voto finale). Conclusione come scritta: "un grave furto di democrazia", letta qui come "la
  legge va contro la volontà popolare" (`[definition]` nello snippet). Aggiunta, RICOSTRUITA: il
  rifiuto del 2011 è ancora la volontà popolare, perché da allora non si è votato (`stands`). La
  replica è tratta da F0177, che chiama i voti passati "qualche referendum ideologico ... dove la
  paura dell'olocausto nucleare l'ha fatta da padrona"; RICOSTRUITA da essa: un esito dettato dalla
  paura non resta la volontà popolare (`noStand`). F0177 lo dice dei referendum passati nel loro
  insieme ("qualche referendum"); applicarlo al voto del 2011 (`fear`) è un'ulteriore
  ricostruzione. La replica usa anche la lettura che la legge vada contro la volontà popolare solo
  se il rifiuto vale ancora (`onlyIf`, `[definition]` nello snippet). Le due regole `stands` e
  `noStand` sono in conflitto solo insieme ai fatti del 2011 e a `fear`: senza `fear` possono valere
  entrambe: un modello ha le due regole e un esito del 2011 non dettato dalla paura
  (`N1_readings_without_fear_model`). F0177 non sviluppa a
  lungo questo punto; la replica è la sua premessa resa esplicita, non il suo argomento principale. Se l'esito di un
  referendum vincoli giuridicamente il legislatore è una questione giuridica che questa pagina non
  formalizza: richiederebbe i testi giuridici ufficiali e la giurisprudenza, e nessun verdetto qui
  si fonda su di essa.
- **A0144.** F0176 riporta la stima del ministro, "Lo stesso Pichetto Fratin parla di 2034-35",
  vi aggiunge la propria valutazione, "probabilmente peccando per ottimismo", e poi "dieci anni per un clima che cambia velocemente e drammaticamente sono tantissimi". F0177
  riporta il cronoprogramma, "il 2033, massimo il 2034", e replica "otto anni passano in fretta".
  Le date sono fatti che ciascun articolo prende dal governo (non verificati qui); gli orizzonti
  sono premesse di valore, RICOSTRUITE dalle due frasi citate. La premessa d'orizzonte più debole
  che dà la conclusione di F0176 a partire dalla data più vicina che esso accetta (2034) è "sotto
  gli 8 anni"; "otto anni passano in fretta" di F0177 è letto come "8 anni sono accettabili". I due
  obiettivi differiscono: F0176 giudica il ritardo rispetto al taglio delle emissioni, F0177
  rispetto a un approvvigionamento senza fonti fossili; il predicato "il ritardo è accettabile per
  l'obiettivo" ha la stessa forma per entrambi, non lo stesso obiettivo, e ciascun articolo ha il
  proprio orizzonte. Un ritardo di 8 con un orizzonte di 8 confuta la conclusione di F0176, e un
  ritardo di 8 con un orizzonte di 7 quella di F0177: le date da sole non decidono nessuna delle due.
- **A0145, F0176.** Esplicita: le rinnovabili "possono tranquillamente essere disponibili grazie
  ai sistemi di accumulo o alle 'smart grids'", un fatto, nessuna fonte indicata. Conclusione:
  puntare sulle "rinnovabili da sole" è possibile, "riducendo progressivamente la quota di
  dipendenza dal gas". Aggiunta, RICOSTRUITA: l'offerta non nucleare con accumuli fornisce almeno la
  domanda (`volume`), la quantità che l'affermazione sulla disponibilità non dichiara. L'articolo
  non indica né un anno né una cifra; `volume` confronta totali annui per un anno, una lettura
  dell'articolo, non un impegno che esso prenda a coprire una data domanda in un dato anno.
- **A0146, F0177.** Esplicita, con fonte: il rapporto di Terna "Adeguatezza Italia" dà 311,3 TWh di
  domanda nel 2025 e 391 TWh nel 2035 (un fatto che l'editoriale cita; non verificato qui).
  Esplicita, senza cifra: "Non basta l'energia solare per coprire il fabbisogno energetico della
  Nazione". Esplicita, senza cifra: "senza il piatto forte, che è il nucleare, non si va da nessuna
  parte", RICOSTRUITA come `mixShort`, un limite sul totale annuo dell'intero mix non nucleare che
  l'articolo non dichiara. L'articolo stesso elenca il resto del mix ("solare, eolico,
  idroelettrico, accumuli"); lo snippet dichiara il solare come parte di esso (`[definition]`).
- **A0147.** Gli input fissati per il confronto: la domanda di 391 TWh (il dato di F0177, non
  contestato da F0176) e un primo reattore nel 2034 (dentro entrambi gli intervalli; nessuno dei due
  articoli fissa quella data). Anche l'esito
  del 2011 è condiviso, ma compare solo nei teoremi di A0143, non in quelli di A0147. Le premesse
  contese: `volume` contro `mixShort` (un fatto su quanto può fornire il mix non nucleare), i due
  orizzonti (un valore), e `stands` contro `noStand` (un'interpretazione del voto del 2011, A0143).
  Contrapporle richiede premesse di confronto che nessuno dei due articoli dichiara: per la
  sufficienza, che entrambi parlino dello stesso anno e della stessa domanda e della stessa offerta
  non nucleare (`sameDemand`, `sameSupply`); per gli orizzonti, che le due attese accettabili siano
  una sola (`sameHorizon`), mentre gli articoli giudicano il ritardo rispetto a obiettivi diversi e
  due orizzonti diversi li soddisfano entrambi (`N5_two_horizons_model`); per il referendum, i fatti
  del 2011 e la lettura `fear` (A0143). `N5_shared_facts_open` mostra che gli input fissati
  per il confronto sono consistenti con le conclusioni di entrambe le parti; `N5_disputed_premises_decide`
  mostra che, dati quei fatti, le premesse contese fissano le conclusioni quantitative, ciascuna
  coppia nel proprio ramo. Nessuna coppia contesa è inconsistente da sola: ogni conflitto richiede
  le premesse di confronto o i fatti elencati sopra. Questo non significa che nessun'altra
  ricostruzione dei due articoli possa collocare il disaccordo altrove.

## Che cosa dicono e non dicono i verdetti

- I controesempi mostrano che, senza la premessa indicata, le altre premesse della riga possono
  valere mentre la conclusione fallisce. Riguardano la forma logica, non l'Italia: "un'offerta non
  nucleare di 400 TWh" in `N4_solar_short_countermodel` è un valore scelto per rendere vere le
  premesse, non una stima.
- Un controllo respinto mostra che la dimostrazione pubblicata usa la premessa che rimuove; la
  necessità è affermata solo dove è indicato un controesempio (le voci `model:` di
  `tools/controls.tsv`).
- Quale delle premesse contese sia vera qui non è deciso. Una di esse (`volume` contro `mixShort`)
  è una questione empirica che nessuno dei due articoli sostiene con una cifra; le altre due sono
  premesse di valore o interpretative, sulle quali nessuna dimostrazione può decidere.

## Come verificare

`lean editorials/snippets/<id>.lean` per una riga; `bash verify.sh` per ogni riga di ogni dominio
(vedere il `README.md` della radice).
