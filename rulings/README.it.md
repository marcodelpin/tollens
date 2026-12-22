[English](README.md) | **Italiano**

# Sentenze

Stato dell'analisi: profondità 3: 2 righe, 2: 4 (criteri soddisfatti singolarmente, su 6 righe: fonte per ogni premessa 6, obiezioni e repliche 2, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Un dominio di Tollens (vedi `README.it.md` per il metodo e i tipi di verdetto). I percorsi sono
relativi alla radice del repository. Questo dominio formalizza il ragionamento delle sentenze a
partire dal loro testo ufficiale: le disposizioni di legge e gli accertamenti su cui la decisione
si fonda, il passaggio che porta alla decisione, e le posizioni che la decisione riporta e
respinge. Lean controlla che la decisione segua dalle premesse come sono enunciate; se una premessa
sia una lettura fedele della sentenza non è controllato da Lean.

## Primo caso: Corte costituzionale, ordinanza 207/2018 e sentenza 242/2019 (caso Cappato)

La Corte d'assise di Milano, nel processo a M. C. per aver aiutato F. A. a raggiungere una
struttura in Svizzera dove F. A. pose fine alla propria vita, ha chiesto alla Corte costituzionale
se l'art. 580 del codice penale (aiuto al suicidio) sia compatibile con la Costituzione. Con
l'ordinanza n. 207 del 2018 la Corte ha esposto le sue ragioni e rinviato la trattazione per dare
al Parlamento il tempo di legiferare; con la sentenza n. 242 del 2019 ha dichiarato l'art. 580
costituzionalmente illegittimo "nella parte in cui non esclude la punibilita'" di chi, con le
modalità previste dagli artt. 1 e 2 della legge n. 219/2017, agevola l'esecuzione del proposito
di suicidio, "autonomamente e liberamente formatosi", di una persona in quattro condizioni, sempre
che una struttura pubblica del servizio sanitario nazionale abbia verificato le condizioni e le
modalità di esecuzione (punto 8 e dispositivo; per i fatti anteriori alla pubblicazione della
sentenza, garanzie equivalenti, punto 7).

**Non esiste un'opinione dissenziente.** Le decisioni della Corte costituzionale italiana sono
pronunciate dalla Corte come collegio e non si pubblicano opinioni separate o dissenzienti. La
posizione contraria è quindi formalizzata a partire dalle posizioni che la sentenza stessa
riporta, ciascuna attribuita: l'Avvocatura generale dello Stato (per il Presidente del Consiglio
dei ministri, interveniente) e il principio che il giudice rimettente attribuisce al testo del
1930.

### Le quattro condizioni e le condizioni procedurali

Nelle parole della Corte (242/2019, punto 2.3, che cita la 207/2018) la persona è "(a) affetta da
una patologia irreversibile e (b) fonte di sofferenze fisiche o psicologiche, che trova
assolutamente intollerabili, la quale sia (c) tenuta in vita a mezzo di trattamenti di sostegno
vitale, ma resti (d) capace di prendere decisioni libere e consapevoli". In Lean: `Irreversible`,
`Intolerable`, `Sustained`, `Capable`. Le condizioni procedurali (punto 8): le condizioni e le
modalità di esecuzione verificate da una struttura pubblica del servizio sanitario nazionale,
previo parere del comitato etico territorialmente competente (`Verified`). La declaratoria
richiede inoltre un proposito formatosi autonomamente e liberamente e le modalità previste dagli
artt. 1 e 2 della legge n. 219/2017 (`FreelyFormed`, `ByLaw219`, in A0129).

### L'argomento della Corte

- **Il passaggio dalla legge n. 219/2017 (A0124).** La legge n. 219/2017 riconosce a ogni persona
  capace di agire il diritto di rifiutare qualsiasi trattamento, anche necessario alla
  sopravvivenza (art. 1, c. 5), e consente al medico, con il consenso del paziente, la sedazione
  palliativa profonda continua in associazione con la terapia del dolore in presenza di
  sofferenze refrattarie ai trattamenti (art. 2, c. 2). La Corte, citando la 207/2018, legge
  l'art. 2, c. 2 come disposizione che "non puo' non riferirsi anche alle sofferenze provocate al
  paziente dal suo legittimo rifiuto di trattamenti di sostegno vitale", e conclude che il malato
  può già prendere "la decisione di accogliere la morte" con la richiesta di interruzione dei
  trattamenti di sostegno vitale e la contestuale sedazione profonda continua (punto 2.3). In Lean
  la richiesta e il consenso sono condizioni interne a quel permesso (`lawfulDeath`); il passaggio
  non usa né l'irreversibilità né le sofferenze intollerabili. La lettura che la Corte dà
  dell'art. 2, c. 2 è formalizzata come `refractory`, che fa derivare dalla richiesta di
  interruzione una sofferenza refrattaria: che l'interruzione la provochi è assunto dentro la
  premessa (una ricostruzione).
- **La premessa di parità di trattamento (A0125).** Il passaggio della Corte dal rifiuto
  all'aiuto (punto 2.3): "non vi e' ragione per la quale il medesimo valore debba tradursi in un
  ostacolo assoluto, penalmente presidiato" all'accoglimento della richiesta di aiuto del malato.
  In Lean è la premessa `ratio`; con l'accertamento della Corte che il divieto assoluto limita la
  libertà di autodeterminazione del malato nella scelta delle terapie (`limits`) e con il criterio
  costituzionale della 207/2018, punto 9 (`test`), dà il giudizio della Corte sul divieto assoluto:
  nelle quattro condizioni il divieto è illegittimo in quella parte. Senza `ratio` quella
  conclusione non segue (controesempio). Il teorema non è la declaratoria: le condizioni che la
  declaratoria aggiunge (un proposito formatosi autonomamente e liberamente, le modalità della
  legge n. 219/2017, la verifica) non vi compaiono.
- **L'ambito dell'esenzione (A0129).** Per l'aiuto prestato dopo la pubblicazione della sentenza,
  la disposizione come modificata esclude la punibilità solo quando ricorrono tutte le quattro
  condizioni, un proposito formatosi autonomamente e liberamente, le modalità degli artt. 1 e 2
  della legge n. 219/2017 e la verifica; fuori di esse l'art. 580 continua ad applicarsi. Per i
  fatti anteriori la sentenza ammette garanzie "sostanzialmente equivalenti" (punto 7), che A0129
  non formalizza. La Corte ha anche respinto la richiesta più ampia del giudice
  rimettente, che l'aiuto non incidente sulla decisione non fosse mai punibile (punto 2.2); la
  richiesta è qui riportata, non formalizzata.

### Le posizioni contrarie riportate dalla sentenza

- **L'Avvocatura generale dello Stato (A0126).** Come riportato nella sentenza (Ritenuto in
  fatto, punto 2): il diritto di rifiutare le cure "non implicherebbe affatto quello di ottenere
  un aiuto al suicidio", e la libertà di porre fine alla propria esistenza dovrebbe essere
  "assicurata usque ad vitae supremum exitum", con l'esecuzione riservata esclusivamente
  all'interessato, così che un ripensamento resti possibile fino all'ultimo istante; per queste
  ragioni l'Avvocatura dice l'incriminazione "intrinsecamente ragionevole". Il primo punto nega
  che il diritto di rifiutare le cure dia un diritto a ottenere un aiuto. La `ratio` della Corte
  riguarda se un divieto assoluto sia richiesto, non un diritto a ottenere un aiuto, e la Corte
  non crea alcun obbligo per i medici di prestarlo, lasciando ciascun medico libero di rifiutare
  (punto 6): il primo punto e la conclusione della Corte possono valere insieme, e il primo punto
  è qui riportato, non formalizzato. Il secondo punto è formalizzato in A0126, come
  ricostruzione: leggere "ragionevole" come "richiesto", e il passaggio dall'esecuzione riservata
  all'interessato al divieto (`rethink`), sono di questa formalizzazione.
- **La vita come bene indisponibile (A0127, A0128).** Il giudice rimettente descrive l'art. 580
  nella forma del 1930 come fondato sul "principio di sacralita' e indisponibilita' della vita"
  (Ritenuto in fatto, punto 1). La sentenza stessa, citando la 207/2018, afferma che dall'art. 2
  della Costituzione discende "il dovere ... di tutelare la vita di ogni individuo" (punto 2.2), e
  che la ratio dell'art. 580 è la tutela della vita, "soprattutto delle persone piu' deboli e
  vulnerabili" (punto 2.2). Sono formalizzate due letture dell'indisponibilità: un divieto di
  aiuto richiesto per ogni persona (A0127), e la tesi più forte che nessuna persona possa
  lecitamente prendere la decisione di accogliere la morte (A0128).

## Righe

| id | argomento | verdetto (Lean) | premessa decisiva | fonte |
|----|-----------|-----------------|-------------------|-------|
| A0124 | il passaggio dalla legge n. 219/2017: una persona tenuta in vita da trattamenti di sostegno vitale e capace di decidere può già lecitamente prendere la decisione di accogliere la morte, chiedendo l'interruzione dei trattamenti con la sedazione profonda continua (`law219_step`) | VALIDO: dal diritto di rifiutare i trattamenti e dalla norma sulla sedazione con la sua condizione del consenso (`refusal`, `sedation`), con le letture della Corte `capacity`, `refractory` e `lawfulDeath`; la richiesta di interruzione e il consenso alla sedazione sono condizioni interne al permesso che `lawfulDeath` conclude; l'irreversibilità e le sofferenze intollerabili non sono usate da questo passaggio | la lettura della Corte `refractory`, come formalizzata: per chi è tenuto in vita da trattamenti di sostegno vitale, può rifiutarli e ne chiede l'interruzione, si assume presente una sofferenza refrattaria; che l'interruzione la provochi è assunto dentro la premessa da questa formalizzazione (ricostruzione) | legge n. 219/2017, art. 1 c. 5 e art. 2 c. 2; 242/2019, punto 2.3 |
| A0125 | il giudizio della Corte sul divieto assoluto: nelle quattro condizioni il divieto penale assoluto di aiuto limita l'autodeterminazione senza essere richiesto ed è illegittimo in quella parte (`unconstitutional_in_part`); non è la declaratoria, le cui condizioni ulteriori (un proposito formatosi autonomamente e liberamente, le modalità della legge n. 219/2017, la verifica) qui non sono premesse | VALIDO: dalla conclusione di A0124, dalla premessa di parità di trattamento, dal limite all'autodeterminazione e dal criterio costituzionale; senza la premessa di parità di trattamento la conclusione fallisce in un controesempio (`without_ratio_countermodel`) | `ratio`, la premessa di parità di trattamento | 242/2019, punto 2.3; 207/2018, punto 9 |
| A0126 | la posizione dell'Avvocatura generale dello Stato, un'obiezione riportata dalla sentenza, ricostruita: nelle quattro condizioni il divieto di aiuto è richiesto (`state_position`) | VALIDO: da `reserved` e dal ponte `rethink`, che è una ricostruzione (la sentenza riporta la conclusione come incriminazione intrinsecamente ragionevole); delle quattro condizioni la prova usa solo la capacità di decidere; la risposta della Corte a questa conclusione è la `ratio` di A0125, che con `lawful` dà l'opposto per una persona nelle quattro condizioni | `rethink`: ciò che deve restare riservato all'interessato non può essere compiuto con l'aiuto di altri, quindi il divieto è richiesto (ricostruzione) | 242/2019, Ritenuto in fatto, punto 2 |
| A0127 | le premesse della Corte contro "la vita è un bene indisponibile", letta come divieto richiesto per ogni persona (`court_vs_indisponibility`) | INCONSISTENTE: il caso accertato dalla Corte, la conclusione di A0124, la premessa di parità di trattamento e l'indisponibilità implicano il falso; CONSISTENTE: tre qualsiasi delle quattro valgono in un modello, quindi l'insieme è minimo (`no_case_model`, `no_lawful_model`, `no_ratio_model`, `no_indisponible_model`) | una qualsiasi delle quattro; la Corte mantiene `ratio` e lascia `indisponible`; la lettura contraria mantiene `indisponible` e, se accetta anche il caso `caseA`, deve lasciare `ratio` o la conclusione di A0124 | 242/2019, punti 2.2 e 2.3; Ritenuto in fatto, punto 1 |
| A0128 | una lettura forte dell'indisponibilità: nessuna persona può lecitamente prendere la decisione di accogliere la morte (`strong_indisponibility_vs_law219`) | INCONSISTENTE: con la conclusione di A0124 e il caso, senza la premessa di parità di trattamento: questa lettura contrasta con la lettura che la Corte dà della legge n. 219/2017, non solo con la sentenza | `strongIndisponible` contro `lawful` | legge n. 219/2017; 242/2019, punto 2.3 |
| A0129 | l'ambito dell'esenzione: l'art. 580 c.p. come modificato, per l'aiuto prestato dopo la pubblicazione della 242/2019 (`exemption_scope`) | VALIDO: dal solo `amended`, due conseguenze per l'aiuto prestato dopo la pubblicazione: l'aiuto a una persona non tenuta in vita da trattamenti di sostegno vitale, e l'aiuto senza la verifica di una struttura sanitaria pubblica, restano punibili, letto per un suicidio che avviene (gli altri elementi del reato sono lasciati da parte); i fatti anteriori, per i quali la sentenza ammette garanzie sostanzialmente equivalenti, non sono coperti | `amended`: dopo la pubblicazione l'esenzione richiede insieme le quattro condizioni, un proposito formatosi autonomamente e liberamente, le modalità della legge n. 219/2017 e la verifica | art. 580 c.p. come modificato dalla 242/2019, punti 7 e 8 |

Ogni riga ha uno snippet autonomo `rulings/snippets/<id>.lean` e un controllo negativo
`rulings/controls/<id>_control.lean`. Ogni controllo indebolisce la premessa indicata nella colonna
"premessa decisiva" e la dimostrazione fallisce: la dimostrazione pubblicata usa quella premessa.
Per A0125 e A0127 i controlli affermano inoltre, in ciascun modello dichiarato nello snippet, la
premessa che il modello toglie, e `decide` la confuta: lì i modelli mostrano che la conclusione
(A0125) o il contrasto (A0127) ha bisogno della premessa. `bash verify.sh` li ricontrolla tutti.

Che cosa le righe non affermano. Non dicono se una premessa sia vera: la premessa di parità di
trattamento e l'indisponibilità sono giudizi di valore, contrassegnati come premesse negli
snippet. Non formalizzano l'intera sentenza: le questioni di ammissibilità, le ragioni del rinvio
nella 207/2018, il riferimento all'art. 117 della Costituzione e alla Convenzione europea
(assorbito, punto 8), la regola per i fatti anteriori alla pubblicazione ("modalita'
equivalenti", punto 7), la negazione dell'Avvocatura di un diritto a ottenere un aiuto, la
questione del rimettente sulla pena e le decisioni successive sull'art. 580 restano fuori.

## Premesse in parole e loro fonti

Ogni premessa è un'ipotesi del suo teorema in `Proofs/Rulings/Cappato.lean`, con una riga di
etichetta: `[legal premise]` una disposizione di legge, `[fact]` un accertamento della Corte,
`[Court's premise]` un passaggio della Corte (marcato `[interpretive premise]` dove è una lettura
di un testo), `[Avvocatura's premise]` una premessa che la sentenza attribuisce all'Avvocatura
generale dello Stato (`rethink`, come dice il suo commento, è la ricostruzione di un legame che la
sentenza non enuncia), `[moral premise]` un giudizio di valore. Ogni riga indica la fonte (id F
sotto) e il punto.

- A0124: `refusal` e `sedation` (legge n. 219/2017, art. 1 c. 5, art. 2 c. 2, F0159); `capacity`,
  `refractory`, `lawfulDeath` (242/2019, punto 2.3, F0156). La richiesta di interruzione
  (`RequestsWithdrawal`) e il consenso alla sedazione (`ConsentsSedation`) sono condizioni interne
  a `lawfulDeath`.
- A0125: `lawful` (A0124), `ratio`, `limits` (242/2019, punto 2.3, F0156), `test` (207/2018,
  punto 9, F0157).
- A0126: `reserved` (242/2019, Ritenuto in fatto, punto 2, F0156); `rethink`, una ricostruzione
  del legame tra `reserved` e la conclusione che la sentenza riporta (stesso punto).
- A0127, A0128: `caseA` (242/2019, punto 2.3, F0156), `lawful`, `ratio` come sopra,
  `indisponible` (242/2019, Ritenuto in fatto, punto 1, F0156, che riferisce la tesi del rimettente);
  `strongIndisponible`, una lettura più forte ricostruita qui dallo stesso punto.
- A0129: `amended` (art. 580 c.p., F0158, come modificato dalla 242/2019, punto 8 e dispositivo,
  F0156), per l'aiuto prestato dopo la pubblicazione (`After`; i fatti anteriori, punto 7, non sono
  formalizzati).

## Fonti

Si usano solo testi ufficiali. Il testo della sentenza sul sito della Corte non è stato letto
dagli strumenti usati per questa pagina (il sito chiede un controllo ai browser automatici): è
stato usato il testo della Gazzetta Ufficiale.

- F0156 Corte costituzionale, sentenza 25 settembre - 22 novembre 2019, n. 242, Gazzetta
  Ufficiale, 1a Serie Speciale - Corte costituzionale, n. 48 del 27-11-2019,
  https://www.gazzettaufficiale.it/eli/gu/2019/11/27/48/s1/pdf. Letta (Ritenuto in fatto, punti
  1-3; Considerato in diritto, punti 2-9).
- F0157 Corte costituzionale, ordinanza 24 ottobre - 16 novembre 2018, n. 207, Gazzetta
  Ufficiale, 1a Serie Speciale - Corte costituzionale, n. 46 del 21-11-2018. Letta (punti 5, 8, 9).
- F0158 Codice penale, art. 580 (Istigazione o aiuto al suicidio), testo vigente su Normattiva,
  https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:regio.decreto:1930-10-19;1398~art580,
  con la nota che registra la declaratoria della 242/2019. Letto.
- F0159 Legge 22 dicembre 2017, n. 219 (Norme in materia di consenso informato e di disposizioni
  anticipate di trattamento), testo vigente su Normattiva,
  https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:2017-12-22;219. Letta (art. 1, art. 2).

Le citazioni sono nella grafia del testo della Gazzetta Ufficiale (apostrofo per l'accento finale).
