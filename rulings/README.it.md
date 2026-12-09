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
costituzionalmente illegittimo "nella parte in cui non esclude la punibilita'" di chi agevola il
suicidio di una persona in quattro condizioni, a condizioni procedurali (punto 8).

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
previo parere del comitato etico territorialmente competente (`Verified`).

### L'argomento della Corte

- **Il passaggio dalla legge n. 219/2017 (A0124).** La legge n. 219/2017 riconosce a ogni persona
  capace di agire il diritto di rifiutare qualsiasi trattamento, anche necessario alla
  sopravvivenza (art. 1, c. 5), e consente la sedazione palliativa profonda continua in presenza
  di sofferenze refrattarie ai trattamenti (art. 2, c. 2). La Corte legge queste disposizioni come
  già tali da consentire a una persona nelle quattro condizioni di prendere "la decisione di
  accogliere la morte" rifiutando i trattamenti di sostegno vitale con la sedazione (punto 2.3).
- **La premessa di parità di trattamento (A0125).** Il passaggio della Corte dal rifiuto
  all'aiuto (punto 2.3): "non vi e' ragione per la quale il medesimo valore debba tradursi in un
  ostacolo assoluto, penalmente presidiato" all'accoglimento della richiesta di aiuto del malato.
  In Lean è la premessa `ratio`; con l'accertamento della Corte che il divieto assoluto limita la
  libertà di autodeterminazione del malato nella scelta delle terapie (`limits`) e con il criterio
  costituzionale della 207/2018, punto 9 (`test`), dà la conclusione. Senza `ratio` la conclusione
  non segue (controesempio).
- **L'ambito dell'esenzione (A0129).** La disposizione come modificata esclude la punibilità
  dell'aiuto solo quando le quattro condizioni e la verifica ricorrono tutte; fuori di esse l'art.
  580 continua ad applicarsi. La Corte ha anche respinto la richiesta più ampia del giudice
  rimettente, che l'aiuto non incidente sulla decisione non fosse mai punibile (punto 2.2); la
  richiesta è qui riportata, non formalizzata.

### Le posizioni contrarie riportate dalla sentenza

- **L'Avvocatura generale dello Stato (A0126).** Come riportato nella sentenza (Ritenuto in
  fatto, punto 2): il diritto di rifiutare le cure "non implicherebbe affatto quello di ottenere
  un aiuto al suicidio", e la libertà di porre fine alla propria esistenza dovrebbe essere
  "assicurata usque ad vitae supremum exitum", con l'esecuzione riservata esclusivamente
  all'interessato, così che un ripensamento resti possibile fino all'ultimo istante. Il primo
  punto nega la `ratio` della Corte (il controesempio di A0125); il secondo è formalizzato in
  A0126.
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
| A0124 | il passaggio dalla legge n. 219/2017: una persona nelle quattro condizioni può già lecitamente prendere la decisione di accogliere la morte (`law219_step`) | VALIDO: dal diritto di rifiutare i trattamenti e dalla norma sulla sedazione, con la lettura che ne dà la Corte; l'irreversibilità non è usata da questo passaggio | la lettura della Corte `refractory`: la norma sulla sedazione copre anche le sofferenze causate da un rifiuto lecito | legge n. 219/2017, art. 1 c. 5 e art. 2 c. 2; 242/2019, punto 2.3 |
| A0125 | la conclusione della Corte: art. 580 c.p. illegittimo nella parte in cui punisce l'aiuto nelle quattro condizioni (`unconstitutional_in_part`) | VALIDO: dalla conclusione di A0124, dalla premessa di parità di trattamento, dal limite all'autodeterminazione e dal criterio costituzionale; senza la premessa di parità di trattamento la conclusione fallisce in un controesempio (`without_ratio_countermodel`) | `ratio`, la premessa di parità di trattamento | 242/2019, punti 2.3 e 8; 207/2018, punto 9 |
| A0126 | la posizione dell'Avvocatura generale dello Stato, un'obiezione riportata dalla sentenza: il divieto di aiuto è richiesto in ogni caso, comprese le quattro condizioni (`state_position`) | VALIDO: dalle sue due premesse; la risposta della Corte è la premessa di parità di trattamento di A0125 | `reserved`: l'esecuzione della decisione deve restare riservata all'interessato | 242/2019, Ritenuto in fatto, punto 2 |
| A0127 | le premesse della Corte contro "la vita è un bene indisponibile", letta come divieto richiesto per ogni persona (`court_vs_indisponibility`) | INCONSISTENTE: il caso accertato dalla Corte, la conclusione di A0124, la premessa di parità di trattamento e l'indisponibilità implicano il falso; CONSISTENTE: tre qualsiasi delle quattro valgono in un modello, quindi l'insieme è minimo (`no_case_model`, `no_lawful_model`, `no_ratio_model`, `no_indisponible_model`) | una qualsiasi delle quattro; la Corte mantiene `ratio` e lascia `indisponible`, la lettura contraria mantiene `indisponible` e deve lasciare `ratio` o la conclusione di A0124 | 242/2019, punti 2.2 e 2.3; Ritenuto in fatto, punto 1 |
| A0128 | una lettura forte dell'indisponibilità: nessuna persona può lecitamente prendere la decisione di accogliere la morte (`strong_indisponibility_vs_law219`) | INCONSISTENTE: con la conclusione di A0124 e il caso, senza la premessa di parità di trattamento: questa lettura contrasta con la lettura che la Corte dà della legge n. 219/2017, non solo con la sentenza | `strongIndisponible` contro `lawful` | legge n. 219/2017; 242/2019, punto 2.3 |
| A0129 | l'ambito dell'esenzione: l'art. 580 c.p. come modificato (`exemption_scope`) | VALIDO: l'aiuto a una persona non tenuta in vita da trattamenti di sostegno vitale, e l'aiuto senza la verifica di una struttura sanitaria pubblica, restano punibili | `amended`: l'esenzione richiede insieme le quattro condizioni e la verifica | art. 580 c.p. come modificato dalla 242/2019, punto 8 |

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
equivalenti") e la questione del rimettente sulla pena restano fuori.

## Premesse in parole e loro fonti

Ogni premessa è un'ipotesi del suo teorema in `Proofs/Rulings/Cappato.lean`, con una riga di
etichetta: `[legal premise]` una disposizione di legge, `[fact]` un accertamento della Corte,
`[Court's premise]` un passaggio della Corte (marcato `[interpretive premise]` dove è una lettura
di un testo), `[Avvocatura's premise]` una premessa che la sentenza attribuisce all'Avvocatura
generale dello Stato, `[moral premise]` un giudizio di valore. Ogni riga indica la fonte (id F
sotto) e il punto.

- A0124: `refusal` e `sedation` (legge n. 219/2017, art. 1 c. 5, art. 2 c. 2, F0159); `capacity`,
  `refractory`, `lawfulDeath` (242/2019, punto 2.3, F0156).
- A0125: `lawful` (A0124), `ratio`, `limits` (242/2019, punto 2.3, F0156), `test` (207/2018,
  punto 9, F0157).
- A0126: `reserved`, `rethink` (242/2019, Ritenuto in fatto, punto 2, F0156).
- A0127, A0128: `caseA` (242/2019, punto 2.3, F0156), `lawful`, `ratio` come sopra,
  `indisponible` e `strongIndisponible` (242/2019, Ritenuto in fatto, punto 1, F0156).
- A0129: `amended` (art. 580 c.p., F0158, come modificato dalla 242/2019, punto 8, F0156).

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
