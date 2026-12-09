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
| A0143 | F0176, democrazia: gli elettori hanno respinto il nucleare nel referendum del 2011, da allora nessun voto, la legge del 2026 lo reintroduce; dunque la legge va contro la volontà popolare. Replica tratta da F0177: l'esito del 2011 fu dettato dalla paura | VALIDO solo con la premessa aggiunta `stands`; INVALIDO senza di essa (controesempio `N1_without_stands_countermodel`); VALIDO (la replica, `N1_reply_not_against`); INCONSISTENTE (le due letture insieme, `N1_readings_inconsistent`) | RICOSTRUITA, interpretativa: un rifiuto per referendum resta la volontà popolare fino a un nuovo voto popolare (`stands`); la replica lo nega per un esito dettato dalla paura (`noStand`) |
| A0144 | Il ritardo: F0176 dice che il primo reattore arriva nel 2034-35 ed è troppo tardi per tagliare le emissioni; F0177 replica a quell'obiezione (`N2_delay_acceptable`): 2033, al massimo 2034, e otto anni passano in fretta | VALIDO solo con la premessa aggiunta (orizzonte di Ambrosi, `N2_delay_too_long`); VALIDO solo con la premessa aggiunta (orizzonte di Sola, `N2_delay_acceptable`); CONSISTENTE (le date si sovrappongono nel 2034, `N2_dates_overlap`) | RICOSTRUITA, un valore: l'orizzonte accettabile `H` (sotto gli 8 anni per F0176, almeno 8 per F0177); le date da sole non decidono (`N2_dates_alone_countermodel`) |
| A0145 | F0176, sufficienza: le rinnovabili sono disponibili quando servono grazie agli accumuli e alle smart grid; dunque esiste un'offerta che copre la domanda senza nucleare | VALIDO solo con la premessa aggiunta `volume`; INVALIDO dalla sola disponibilità (controesempio `N3_availability_alone_countermodel`) | RICOSTRUITA, un fatto: l'offerta a basse emissioni non nucleare con accumuli copre l'intera domanda (`volume`); nessuna cifra indicata |
| A0146 | F0177, domanda: la domanda sale a 391 TWh nel 2035 (Terna), il solare da solo non basta; dunque serve il nucleare. È la risposta di F0177 alla posizione delle sole rinnovabili di A0145 | VALIDO con `mixShort` (affermata, nessuna cifra indicata); INVALIDO senza di essa (controesempio `N4_solar_short_countermodel`) | un fatto affermato senza cifra: l'intero mix non nucleare (solare, eolico, idroelettrico, accumuli) non copre la domanda (`mixShort`); "il solare non basta" non lo dà |
| A0147 | Dove i due articoli sono in disaccordo: l'insieme minimo di premesse su cui girano le loro conclusioni | INCONSISTENTE (sufficienza, `N5_sufficiency_inconsistent`); INCONSISTENTE (orizzonte, `N5_horizon_inconsistent`); CONSISTENTE (i fatti condivisi sono aperti a entrambe le parti, `N5_shared_facts_open`); VALIDO (le premesse contese decidono, `N5_disputed_premises_decide`) | un fatto (il mix non nucleare può coprire 391 TWh?) e due valori (il ritardo accettabile; se il referendum del 2011 vincola ancora); con A0143 |

### Le premesse in parole e le loro fonti

- **A0143, F0176.** Esplicite: gli elettori sono stati chiamati "l'ultima volta nel 2011" e "in
  massa si sono espressi contro questa fonte di energia": due fatti, nessuna fonte indicata oltre
  l'articolo. Esplicita: la legge reintroduce il nucleare (un fatto; entrambi gli articoli riportano
  il voto finale). Conclusione come scritta: "un grave furto di democrazia", letta qui come "la
  legge va contro la volontà popolare" (`[definition]` nello snippet). Aggiunta, RICOSTRUITA: il
  rifiuto del 2011 è ancora la volontà popolare, perché da allora non si è votato (`stands`). La
  replica è tratta da F0177, che chiama i voti passati "qualche referendum ideologico ... dove la
  paura dell'olocausto nucleare l'ha fatta da padrona"; RICOSTRUITA da essa: un esito dettato dalla
  paura non resta la volontà popolare (`noStand`). F0177 non sviluppa a lungo questo punto; la
  replica è la sua premessa resa esplicita, non il suo argomento principale. Se l'esito di un
  referendum vincoli giuridicamente il legislatore è una questione giuridica che questa pagina non
  formalizza: richiederebbe i testi giuridici ufficiali e la giurisprudenza, e nessun verdetto qui
  si fonda su di essa.
- **A0144.** F0176 cita la stima del ministro, "2034-35, probabilmente peccando per ottimismo", e
  aggiunge "dieci anni per un clima che cambia velocemente e drammaticamente sono tantissimi". F0177
  riporta il cronoprogramma, "il 2033, massimo il 2034", e replica "otto anni passano in fretta".
  Le date sono fatti che ciascun articolo prende dal governo (non verificati qui); gli orizzonti
  sono premesse di valore, RICOSTRUITE dalle due frasi citate. La premessa d'orizzonte più debole
  che dà la conclusione di F0176 a partire dalla data più vicina che esso accetta (2034) è "sotto
  gli 8 anni"; "otto anni passano in fretta" di F0177 è letto come "8 anni sono accettabili". I due
  obiettivi differiscono: F0176 giudica il ritardo rispetto al taglio delle emissioni, F0177
  rispetto a un approvvigionamento senza fonti fossili; il predicato "il ritardo è accettabile per
  l'obiettivo" ha la stessa forma per entrambi, non lo stesso obiettivo.
- **A0145, F0176.** Esplicita: le rinnovabili "possono tranquillamente essere disponibili grazie
  ai sistemi di accumulo o alle 'smart grids'", un fatto, nessuna fonte indicata. Conclusione:
  puntare sulle "rinnovabili da sole" è possibile. Aggiunta, RICOSTRUITA: l'offerta non nucleare con
  accumuli fornisce almeno la domanda (`volume`), la quantità che l'affermazione sulla disponibilità
  non dichiara.
- **A0146, F0177.** Esplicita, con fonte: il rapporto di Terna "Adeguatezza Italia" dà 311,3 TWh di
  domanda nel 2025 e 391 TWh nel 2035 (un fatto che l'editoriale cita; non verificato qui).
  Esplicita, senza cifra: "Non basta l'energia solare per coprire il fabbisogno energetico della
  Nazione". Esplicita, senza cifra: "senza il piatto forte, che è il nucleare, non si va da nessuna
  parte", letta come `mixShort`. L'articolo stesso elenca il resto del mix ("solare, eolico,
  idroelettrico, accumuli"); lo snippet dichiara il solare come parte di esso (`[definition]`).
- **A0147.** I fatti condivisi: la domanda di 391 TWh (citata da F0177, non contestata da F0176),
  un primo reattore nel 2034 (dentro entrambi gli intervalli), l'esito del 2011. Le premesse
  contese: `volume` contro `mixShort` (un fatto su quanto può fornire il mix non nucleare), i due
  orizzonti (un valore), e `stands` contro `noStand` (un'interpretazione del voto del 2011, A0143).
  `N5_shared_facts_open` mostra che i fatti condivisi sono consistenti con le conclusioni di
  entrambe le parti; `N5_disputed_premises_decide` mostra che, dati i fatti condivisi, le premesse
  contese fissano le conclusioni. "Minimo" qui significa: i soli fatti condivisi non decidono
  nessuna delle conclusioni, e ciascuna coppia contesa è inconsistente da sola; non significa che
  nessun'altra ricostruzione dei due articoli possa collocare il disaccordo altrove.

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
