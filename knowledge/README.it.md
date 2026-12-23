[English](README.md) | **Italiano**

# Che cosa possiamo sapere - Hume sull'induzione e il circolo cartesiano

Stato dell'analisi: profondità 3: 3 righe, 2: 1 (criteri soddisfatti singolarmente, su 4 righe: fonte per ogni premessa 4, obiezioni e repliche 3, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Un dominio di Tollens (vedi `README.it.md` nella radice per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/Knowledge/Classics.lean`, un blocco per riga
(A0156-A0159); ogni riga ha uno snippet autonomo `knowledge/snippets/<id>.lean` e un controllo negativo
`knowledge/controls/<id>_control.lean`.

Solo Lean 4 core (versione fissata in `lean-toolchain`). Guida al metodo v8. Livello di ricerca: 1 (ogni fonte qui
sotto è stata aperta). Passi analizzati: Hume, Treatise 1.3.6, paragrafi 1-12, ed Enquiry sezione 4, parte II, letti per intero;
Reichenbach, sezione 39, con il riassunto di Hume nella sezione 38; i paragrafi delle Meditazioni III e V, delle
Seconde e Quarte Obiezioni e delle Risposte indicati sotto "Fonti", non quelle opere nel loro insieme. Le citazioni
sono tradotte per questa pagina; le parole originali sono nella pagina inglese.

Due classici brevi su ciò che possiamo sapere. Hume chiede che cosa ci porti dai casi che abbiamo osservato a uno che non
abbiamo osservato, e sostiene che nessun argomento può fornire il passo mancante. Arnauld chiede a Descartes come possa provare
Dio con la percezione chiara e poi fidarsi della percezione chiara grazie a Dio. Ciascuno ha una risposta, data qui dal
suo testo: quella di Reichenbach a Hume e quella di Descartes ad Arnauld. Un verdetto dice che cosa segue da quali
premesse; non dice mai chi ha ragione.

## Come leggere questa pagina

- Da `KN1` a `KN4`: i teoremi di A0156, A0157, A0158 e A0159, nell'ordine della pagina. I numeri con la F sono fonti; T ed E sono
  il Treatise e l'Enquiry di Hume, con i numeri di paragrafo.
- VALIDO significa "segue dalle premesse", non "vero". INVALIDO significa che un controesempio rende vere le premesse e
  falsa la conclusione. INCONSISTENTE significa che le premesse insieme implicano il falso; non dice quale vada
  abbandonata. CONSISTENTE significa che un modello le rende tutte vere insieme; non dice che siano vere.
- `[Hume's premise]`, `[Reichenbach's premise]`, `[Descartes's premise]`, `[Arnauld's premise]` (premessa di Hume, di Reichenbach,
  di Descartes, di Arnauld), `[definition]` (definizione): il sostenitore o il genere di una premessa, nei commenti degli
  snippet. `[fact, stipulated]`: un fatto assunto dal caso, non affermato da questa pagina.
- RICOSTRUITA (RECONSTRUCTED nei commenti): aggiunta da questa pagina perché l'argomento segua, oppure clausola aggiunta alla
  premessa di un autore; nessuna fonte la enuncia in quelle parole. Un verdetto che poggia su una premessa simile porta il segno `+`.
- Un testimone è un modello in cui tutte le premesse di un teorema VALIDO valgono insieme, così che il
  verdetto non poggi su premesse che si contraddicono.
- "Uniformità": che i casi non osservati somiglino a quelli osservati. "La regola": che tutto ciò che è percepito chiaramente
  e distintamente sia vero.
- "Stadio": un momento della ricerca di chi medita; gli stadi sono numerati a partire da un primo,
  e questa è un'assunzione di questa pagina (vedi "Un primo stadio").

## Gli insiemi di premesse

| id | argomento | verdetto (Lean) | premessa che decide |
|----|-----------|-----------------|---------------------|
| A0156 | Hume, Treatise 1.3.6 ed Enquiry 4: dal pane mangiato in passato, che ha nutrito, al pane non ancora mangiato | INVALIDO dai soli casi osservati (`KN1_observed_countermodel`); VALIDO con la premessa che i casi non osservati somiglino a quelli osservati (`KN1_with_uniformity`); INCONSISTENTE: quella premessa intesa di ogni carattere quale che sia, con una cosa osservata e una no, segno `+` (`KN1_uniformity_for_every_feature`); CONSISTENTE: due qualsiasi di quelle tre (`KN1_two_of_three_models`) | `uniformity`, per la coppia di caratteri in questione; Hume la nomina e non la ritiene dimostrabile |
| A0157 | Hume, Enquiry 4.18-4.21 e Treatise 1.3.6.4-7: nessun argomento prova l'uniformità; Reichenbach 1938, sezione 39, risposta a Hume: la regola dell'induzione si può giustificare senza provare vera la sua conclusione | VALIDO: nessun argomento prova l'uniformità (`KN2_no_argument_for_uniformity`); CONSISTENTE: le altre premesse con un argomento dall'esperienza che suppone l'uniformità e la prova, una volta tolta `noCircle` (`KN2_circle_allowed_model`); VALIDO: se una frequenza ha un limite e un metodo qualsiasi vi porta, vi porta la regola dell'induzione (`KN2_rule_finds_limit`); INVALIDO: che il valore posto ora sia vicino al limite (`KN2_present_value_countermodel`) | per Hume `noCircle`, cioè che un argomento che suppone l'uniformità non la prova, con la sua divisione degli argomenti in due generi; per Reichenbach che cosa conti come giustificare una regola, che è detto in parole e non è una premessa |
| A0158 | Arnauld, Quarte Obiezioni, contro Descartes: certi della regola soltanto perché Dio esiste, certi di Dio soltanto per percezione chiara | VALIDO: nessuno è mai certo che Dio esista, né della regola, segno `+` (`KN3_no_certainty`); INCONSISTENTE: le stesse due premesse e qualcuno che è certo che Dio esista, segno `+` (`KN3_circle`); CONSISTENTE: ogni insieme ottenuto togliendo una delle tre (`KN3_sure_of_theorem_model`, `KN3_one_left_out_models`), e tutte e tre quando la ricerca non ha un primo stadio (`KN3_endless_stages_model`) | nessuna da sola: ognuna delle tre, e un primo stadio, serve alla contraddizione, e il verdetto non sceglie fra loro; la risposta di A0159 riguarda `ruleBeforeGod` |
| A0159 | Descartes, Quarte Risposte (con le Seconde), risposta ad Arnauld: ciò che percepiamo chiaramente ora è distinto da ciò che ricordiamo di avere percepito chiaramente | VALIDO: badando alle prove si è certi di Dio senza essere prima certi della regola (`KN4_present_without_rule`); VALIDO: dopo di ciò, quel che si ricorda come percepito chiaramente è certo, segno `+` (`KN4_remembered_after_god`); INVALIDO: lo stesso, se al ricordo serve una certezza di Dio che valga in quello stesso momento (`KN4_remembered_now_countermodel`); INVALIDO: dall'essere certi che Dio esista all'esistenza di Dio (`KN4_sure_not_true_countermodel`); VALIDO con la regola stessa come premessa (`KN4_true_with_rule`) | `presentSure`, cioè che chi percepisce chiaramente qualcosa, mentre vi bada, ne è certo, che parla di certezza e non di verità |

### Le premesse in parole e le loro fonti

- **Il passo e la premessa mancante (A0156)**: E 4.16 (F0190): "Il pane che ho mangiato in passato mi ha nutrito; cioè un
  corpo con tali qualità sensibili era, in quel tempo, dotato di tali poteri segreti: ma ne segue che altro pane debba nutrirmi
  anche in un altro tempo, e che qualità sensibili simili debbano sempre essere accompagnate da simili poteri segreti? La
  conseguenza non sembra affatto necessaria." Da qui `experience`, `alike` e `untried`. `uniformity` è T 1.3.6.4 (F0189): se fosse la ragione a
  determinarci, "procederebbe su quel principio, che i casi di cui non abbiamo avuto esperienza debbano somigliare a quelli di cui
  l'abbiamo avuta, e che il corso della natura continui sempre uniformemente lo stesso". Qui è enunciata per una sola coppia di
  caratteri, l'aspetto del pane e il suo nutrire.
- **L'uniformità di ogni carattere (A0156)**: `everyFeature` è RICOSTRUITA. È la lettura più larga delle parole "debbano
  somigliare"; Hume non la enuncia. `seen` e `unseen`
  dicono soltanto che una cosa è stata osservata e una no.
- **Il bivio di Hume (A0157)**: `twoKinds` è E 4.18: "Tutti i ragionamenti si possono dividere in due generi, cioè il ragionamento
  dimostrativo, o che riguarda le relazioni di idee, e il ragionamento morale, o che riguarda le materie di fatto e l'esistenza"; del secondo
  genere E 4.19 dice che "tutte le nostre conclusioni sperimentali procedono sulla supposizione che il futuro sarà conforme al
  passato". `conceivable` è T 1.3.6.5: "Possiamo almeno concepire un cambiamento nel corso della natura; il che prova a sufficienza che un tale
  cambiamento non è assolutamente impossibile." `noRefutation` è E 4.18: tutto ciò che è intelligibile e si può concepire
  distintamente "non implica contraddizione, e non può mai essere provato falso da alcun argomento dimostrativo o ragionamento
  astratto", al che aggiunge "a priori". `experienceSupposes` è E 4.21: "È impossibile, dunque, che un argomento dall'esperienza possa provare questa
  somiglianza del passato al futuro; poiché tutti questi argomenti sono fondati sulla supposizione di quella somiglianza."
- **Il circolo (A0157)**: E 4.19: provare l'uniformità con argomenti che riguardano l'esistenza "deve essere evidentemente girare in un
  circolo, e dare per concesso ciò che è proprio il punto in questione". `noCircle` lo dice soltanto dell'uniformità, come Hume qui e nel
  "dunque" di E 4.21; non si usa una legge per ogni tesi. Il Treatise ha un principio di questo genere sulle cause: "Lo stesso principio non può essere insieme causa ed effetto di un altro" (T 1.3.6.7).
- **Reichenbach (A0157)**: sezione 39 (F0191). `someMethod` e la conclusione: "se c'è un metodo che porta al limite della
  frequenza, il principio induttivo farà lo stesso". `someMethod` contiene il limite, come le parole che seguono: "se c'è un limite della
  frequenza, il principio induttivo è una condizione sufficiente per trovarlo". `rule` è il procedimento che descrive: possiamo continuare e considerare
  sempre l'ultima frequenza osservata "come il nostro valore migliore". `Settles` è la sua definizione di limite, con 1/d al posto
  del suo numero piccolo.
- **Arnauld (A0158)**: Quarte Obiezioni (F0193): "Il solo scrupolo che mi resta è come si possa evitare un ragionamento circolare nel dire: la sola
  ragione sicura che abbiamo per credere che ciò che percepiamo chiaramente e distintamente sia vero è il fatto che Dio esiste. Ma possiamo essere
  certi che Dio esiste soltanto perché lo percepiamo chiaramente ed evidentemente; dunque, prima di essere certi che Dio esiste, dovremmo
  essere certi che tutto ciò che percepiamo chiaramente ed evidentemente è vero." La prima clausola dà
  `ruleThroughGod`, l'ultima `ruleBeforeGod`, soltanto per Dio, come egli la enuncia. "Prima" è parola di Arnauld nell'ultima (in latino "priusquam"); nella
  prima clausola l'ordine nel tempo è RICOSTRUITO. La clausola di mezzo, che siamo certi di Dio soltanto per percezione chiara, è la ragione da cui
  trae l'ultima con "dunque". I teoremi prendono l'ultima clausola come premessa: perciò non hanno bisogno di quella di mezzo, e non mettono alla
  prova il "dunque". Arnauld esprime uno scrupolo e chiede come si possa evitare il circolo; che nessuno sia mai certo è la conseguenza che questa
  pagina trae dalle due premesse, non una sua tesi.
- **Un primo stadio (A0158)**: gli stadi sono i numeri naturali, dunque la ricerca ne ha un primo. Questa assunzione è RICOSTRUITA: nessuno dei due
  autori la enuncia. Con stadi precedenti senza fine le due premesse sono compatibili con qualcuno che è certo di Dio (`KN3_endless_stages_model`).
- **Che cosa Descartes dice della prima clausola (A0158)**: nelle Quarte Risposte (F0194) ripete le due tesi come proprie. Nella
  Meditazione III (F0192) dice delle due verità, che Dio esiste e che non è ingannatore: "senza la conoscenza di queste due
  verità non vedo come io possa mai essere certo di alcunché". `reached` è la Meditazione V: "dopo che ho riconosciuto che c'è un Dio".
- **La risposta (A0159)**: Quarte Risposte (F0194): "Lì ho distinto le cose che in effetti percepiamo chiaramente da quelle che ricordiamo di avere
  percepito in passato. Infatti, dapprima siamo certi che Dio esiste perché abbiamo badato alle prove che lo stabilivano; ma in seguito ci
  basta ricordare di avere percepito chiaramente qualcosa per essere certi che è vero; ma questo non basterebbe, se non sapessimo
  che Dio esiste e che non ci inganna." `presentSure` ha anche le Seconde Risposte, dove delle cose percepite molto
  chiaramente "quando badiamo abbastanza da vicino alle ragioni da cui dipende la nostra conoscenza di esse" Descartes dice che
  "non possiamo allora dubitarne". `attended`, `later` e `recalled` sono la situazione che la risposta descrive;
  `ruleNotYet` è quella di Arnauld: chi medita non è ancora certo della regola quando arriva a Dio.
- **Una volta, o in quel momento (A0159)**: "se non sapessimo" non dice quando, e i testi ammettono entrambe le letture. `rememberedSure` lo intende come "una volta, a uno stadio
  precedente"; questa clausola è RICOSTRUITA dalla Meditazione V: "dopo che ho riconosciuto che c'è un Dio" (in latino "Postquam vero percepi Deum esse"),
  "anche se non bado più alle ragioni per cui ho giudicato vero questo, purché ricordi di averlo percepito chiaramente
  e distintamente, non si può addurre alcuna ragione contraria che possa mai farmi dubitare della sua verità". L'altra lettura è il controesempio.
  In suo favore c'è il numero 4 delle Seconde Risposte, a cui le Quarte rimandano: lì si chiede se possiamo avere la stessa certezza delle conclusioni
  "durante il tempo in cui ricordiamo che sono state dedotte da principi primi evidenti", e la risposta è che "la possiedono coloro che, in virtù della
  loro conoscenza di Dio, sono consapevoli che la facoltà di intendere data da lui deve tendere alla verità; ma che questa certezza non è condivisa dagli altri" (in latino "qui Deum sic norunt ut
  intelligant"), al presente. Lo stesso passo rimanda poi alla fine della Meditazione V.
- **La regola (A0159)**: `clearTrue` è la Meditazione III: "posso stabilire come regola generale che tutte le cose che percepisco molto
  chiaramente e molto distintamente sono vere"; Descartes vi scrive che "gli sembra" di poterlo già fare.

### Testimoni

- A0156: `KN1_uniform_model`, con un pane mangiato e uno nuovo.
- A0157: `KN2_hume_model` per le cinque premesse di Hume: vi si trovano una dimostrazione che prova un teorema e un argomento
  dall'esperienza che prova che il pane nutrirà; `KN2_present_value_countermodel` soddisfa anche le premesse di `KN2_rule_finds_limit`.
- A0158: `KN3_sure_of_theorem_model`, dove qualcuno è certo di un teorema e nessuno di Dio o della regola. Le premesse parlano
  soltanto di Dio e della regola, e lasciano quindi aperto come si sia certi del teorema.
- A0159: `KN4_reply_model` soddisfa insieme le premesse dei tre teoremi VALIDI.

## A che cosa risponde ogni riga

**A0156.** *Domanda*: dal fatto che ogni pane mangiato finora abbia nutrito segue che il prossimo nutrirà? *Argomento*: i casi osservati
non dicono nulla di un pane non ancora mangiato; si aggiunga che i casi non osservati somigliano a quelli osservati, e la conclusione segue.
*Mostra*: il passo ha bisogno di una premessa che non è fra le osservazioni. Quella premessa non si può intendere di ogni
carattere quale che sia: "è stato osservato" è un carattere che tutti i casi osservati hanno in comune e nessuno degli altri ha. Chi si affida
all'uniformità, dunque, vi si affida per alcuni caratteri e non per altri. *Aperto*: per quali caratteri, e su che base. Hume non nega che
l'inferenza si faccia, e ammette che possa essere giusta: "Ammetterò, se volete, che l'una proposizione si possa giustamente inferire
dall'altra: so di fatto che la si inferisce sempre" (E 4.16). La sua domanda è con quale ragionamento.

**A0157.** *Domanda*: la premessa mancante si può provare? *Argomento*: non con una dimostrazione, perché un cambiamento nel corso della
natura si può concepire; non dall'esperienza, perché ogni argomento dall'esperienza suppone la premessa. *Mostra*: `noCircle`
da sola esclude soltanto gli argomenti che suppongono l'uniformità. Il teorema aggiunge che non ne restano altri: gli argomenti sono di due generi, quelli
dall'esperienza la suppongono tutti, e quelli dimostrativi falliscono per un'altra ragione, che il contrario si può concepire. Dunque
nessun argomento prova l'uniformità, e nel testimone gli argomenti dall'esperienza provano comunque altre cose, supponendola.
Senza `noCircle` le altre premesse lasciano posto a un argomento dall'esperienza che prova l'uniformità mentre la suppone. La risposta
di Reichenbach lascia in piedi il risultato di Hume: delle sue due obiezioni dice che "sono rimaste incrollabili per due secoli, e penso
che lo resteranno finché ci sarà una filosofia scientifica". Risponde invece a un assunto che trova in Hume, che "ogni applicazione giustificata
dell'inferenza induttiva presupponga una dimostrazione che la conclusione è vera". Il suo esempio è un medico che dice: "Non so se
un'operazione salverà quest'uomo, ma se c'è un rimedio, è un'operazione." Allo stesso modo la regola dell'induzione trova il limite di
una frequenza se lo trova un metodo qualsiasi. La prova è breve: la regola pone le frequenze stesse, perciò i valori posti si assestano perché si
assestano le frequenze, e l'altro metodo non fa alcun lavoro. Anche Reichenbach dice che "possiamo inferire dalla definizione del limite" che la regola
vi porta "se c'è un limite". *Aperto*: il prezzo, che egli stesso dichiara. Un limite può non esserci: "Il mondo può essere così
disordinato che ci è impossibile costruire serie con un limite." Il valore tenuto oggi può esserne lontano, come mostra il controesempio:
non sappiamo, scrive, se il numero dei casi sia già abbastanza grande. E la regola non è sola: dice che anche altri metodi convergono, e preferisce
questa come "il valore del rischio più piccolo". Se una regola giustificata in questo senso risponda a ciò che chiede Hume, il "fondamento di questa inferenza" (E
4.21), è il punto in cui i due si separano.

**A0158.** *Domanda*: le due tesi di Descartes formano un circolo? *Argomento*: per essere certi di Dio bisogna prima essere certi della regola,
per essere certi della regola bisogna prima essere certi di Dio, e una ricerca ha un primo stadio. *Mostra*: sulle due premesse nessuno
arriva mai né all'una né all'altra certezza, conseguenza che questa pagina trae dove Arnauld chiede come evitare il circolo; con la premessa che Descartes vi sia arrivato, una contraddizione. Le due tesi di Descartes da sole
non danno contraddizione: il secondo modello di `KN3_one_left_out_models` ha prima Dio, per percezione chiara, e poi la regola. La contraddizione ha bisogno
delle due premesse, dell'arrivo e di un primo stadio; la seconda premessa, `ruleBeforeGod`, è quella che Arnauld trae con "dunque". *Aperto*: se Descartes vi sia impegnato. La frase della Meditazione
III citata sopra, che senza le due verità non vede come possa mai essere certo di alcunché, parla a favore; la risposta di A0159 parla contro.

**A0159.** *Domanda*: la distinzione della risposta evita il circolo, e a quale prezzo? *Argomento*: finché si bada alle prove di Dio non serve
alcuna regola per essere certi; la conoscenza di Dio serve per ciò che è soltanto ricordato, e a quel punto Dio è conosciuto. *Mostra*: in
questa lettura la contraddizione di A0158 non nasce, perché `ruleBeforeGod` non è concessa: Dio è conosciuto per percezione presente, senza la regola. Restano due cose da
pagare. La prima riguarda la memoria: se la certezza di Dio di cui il ricordo ha bisogno dovesse essere rinnovata a ogni momento,
allora, una volta che non si bada più alle prove, sarebbe essa stessa qualcosa di ricordato, e la certezza del teorema non seguirebbe; segue se avere
conosciuto Dio una volta basta. La seconda riguarda la verità: la risposta dà la certezza, e il passo a "Dio esiste" manca se non si assume la
regola. Descartes affronta un dubbio di questo genere nelle Seconde Risposte: "Che c'importa se qualcuno immagina che ciò della cui verità siamo così
fermamente persuasi appaia falso a Dio o a un angelo, e sia quindi, assolutamente parlando, falso?" Una convinzione che nulla può togliere, dice lì, "è
chiaramente la stessa cosa della certezza perfetta". In quella lettura la certezza è tutto ciò che si chiede, e il secondo
prezzo non è un prezzo. *Aperto*: se questo basti, e se la memoria sia tutto ciò per cui la conoscenza di Dio serve. Nelle
Seconde Risposte dice anche di un ateo che "non può essere certo di non ingannarsi nelle cose che gli sembrano più evidenti", e quella frase non
nomina la memoria, anche se il numero 3 si apre con le conclusioni che "possono tornare alla memoria".

**A che cosa risponde ogni replica.** Le parole di Descartes nelle Quarte Risposte rispondono allo scrupolo di Arnauld, e lo dicono ("per provare che non
ho ragionato in circolo"); per il resto rimandano ai numeri 3 e 4 delle Seconde Risposte. Quelli rispondono ad altri critici: il numero 3
all'obiezione che non poteva essere certo di essere una cosa pensante prima di conoscere Dio, il numero 4 alla domanda se Dio possa
ingannare. Il passo sull'angelo viene dal numero 4; questa pagina lo applica al circolo, come fa il suo rimando. La sezione di Reichenbach
risponde alle due obiezioni di Hume come egli le riassume.

## Righe esistenti che poggiano su premesse simili

Controllate negli snippet; lì non si cambia nulla. A0008, A0091 e A0140 sono nel repository [tollens-debates](https://github.com/marcodelpin/tollens-debates).

- *Dai casi osservati a quelli non osservati.* A0091 (economia), `e9_with_invariance`: la trasmissione dalla svalutazione ai prezzi misurata negli
  anni 1975-2009 è portata a una futura uscita dall'euro dalla premessa `invariance`, e senza di essa la riga è INVALIDA: la stessa forma di A0156. A0008 (aborto),
  `neverWill`, e A0140 (etica animale), che il neonato svilupperà la capacità fino alla soglia e l'animale no, enunciano come fatti ciò che accadrà a
  un individuo; fatti simili si conoscono da altri casi. Quest'ultima osservazione è una lettura di questa pagina.
- *Percezione chiara e distinta.* A0039 (classici), la prova di Descartes nella Meditazione V: la definizione `SupremelyPerfect` contiene il
  passo per cui ciò che si percepisce chiaramente e distintamente appartenere a una cosa le appartiene, come dice il suo commento. È `clearTrue` di
  A0159 applicata a una natura. Per A0158 e A0159 quella riga riguarda se l'esistenza di Dio segua da quel passo, non come si sia certi
  del passo. Le righe sul cogito (A0053-A0056) sono collegate e non hanno una premessa simile: Descartes dice che "penso, dunque sono"
  si riconosce "con un semplice atto di visione della mente" (Seconde Risposte, numero 3).

## Che cosa Lean core non può esprimere fedelmente

- **Supporre.** Che un argomento "supponga" una tesi è dato qui come una relazione, senza spiegarla. Un argomento può usare
  l'uniformità come premessa, oppure soltanto seguire una regola che funziona se l'uniformità vale; le parole di Hume ("fondati sulla supposizione")
  coprono entrambe le cose, e chi accetta `noCircle` per la prima può rifiutarla per la seconda. La riga non le separa.
- **Conclusioni probabili.** Le righe chiedono se una conclusione segua, non se diventi probabile. Hume affronta anche la tesi più debole: "la
  probabilità è fondata sulla presunzione di una somiglianza fra gli oggetti di cui abbiamo avuto esperienza e quelli di cui non ne abbiamo avuta; e
  perciò è impossibile che questa presunzione nasca dalla probabilità" (T 1.3.6.7). Non c'è una riga per questo.
- **Causa e abitudine.** La spiegazione che Hume stesso dà di ciò che ci porta all'inferenza, "certi principi che associano fra loro le idee di questi
  oggetti" (T 1.3.6.12), riguarda la mente e non ha una riga.
- **L'assunzione migliore.** La conclusione di Reichenbach è che la regola è giustificata, la "scommessa migliore". Il teorema enuncia il fatto
  sui limiti su cui la costruisce; che questo fatto giustifichi una regola è una sua tesi, soltanto in parole. Le frequenze qui sono serie di frazioni qualsiasi, e
  sono coperti soltanto i limiti che sono frazioni.
- **Certezza.** "Certo" è un solo predicato per Arnauld e Descartes. Descartes separa il conoscere chiaramente dalla "vera scienza" (Seconde
  Risposte, numero 3, sull'ateo), e dice di avere parlato soltanto della scienza "di quelle conclusioni che possono tornare alla memoria senza che
  si badi più alle prove". Letta così, la frase della Meditazione III è più stretta delle sue parole, e `Sure` sta per più di una cosa.
- **Altre letture della risposta.** La distinzione fra percezione presente e ricordata è quella che Descartes oppone ad Arnauld. Altre soluzioni
  discusse da lettori successivi non sono state lette per questa pagina, e nessun verdetto qui le riguarda.

## Fonti

- F0189: Hume 1739, A Treatise of Human Nature, 1.3.6, "Of the inference from the impression to the idea",
  https://davidhume.org/texts/t/1/3/6
- F0190: Hume 1748, An Enquiry concerning Human Understanding, sezione 4, parte II, https://davidhume.org/texts/e/4
- F0191: Reichenbach 1938, Experience and Prediction, sezione 38 (pagine 341-342) e sezione 39 (pagine 348-357), letto in
  https://archive.org/details/experienceandprediction
- F0192: Descartes 1641, Meditazioni III e V, inglese di Haldane e Ross, volume I, pagine 158-159 e 183-185, letto in
  https://archive.org/details/philosophicalwor01desc ; latino in Adam e Tannery, volume VII, pagine 35 e 69-70,
  https://archive.org/details/uvresdedescartes07desc (s lunga e accenti ammodernati qui)
- F0193: Arnauld 1641, Quarte Obiezioni, il passo sul circolo; inglese di Haldane e Ross, volume II, pagina 92, letto in
  https://archive.org/details/philosophicalwor017682mbp ; latino in Adam e Tannery, volume VII, pagina 214
- F0194: Descartes 1641, Seconde Risposte, numeri 3 e 4 (volume II, pagine 38-43) e Quarte Risposte (pagine 114-115), stessi
  volumi; latino in Adam e Tannery, volume VII, pagine 140-146 e 245-246

## Lista di controllo (Guida al metodo v8, regola 5.3)

| regola | risposta |
|---|---|
| 1.1, 4.11 | sì: i passi usati sono nominati e sono stati letti per intero |
| 1.2 | n/a: le unità si citano per paragrafo o pagina dell'autore |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: testi pubblicati, nessuna discussione |
| 1.4 | in parte: nessun interesse dell'analista è stato dichiarato; formalizzazione e testo sono stati scritti con l'assistenza dell'IA |
| 2.1 | sì: ogni posizione cita l'id della sua fonte |
| 2.2, 2.3 | sì: ogni premessa ha un'etichetta, ogni premessa aggiunta è segnata RICOSTRUITA |
| 2.4 | sì: due letture di "se non sapessimo" e due dell'uniformità, ciascuna con il suo teorema; altre letture nominate in parole |
| 2.6 | n/a: nessuno studio è usato |
| 2.7, 2.8 | n/a: i soli fatti sono stipulati dai casi |
| 2.9, 2.10 | sì: livello di ricerca 1; ogni fonte letta nell'originale o, per Descartes e Arnauld, in inglese con il latino accanto |
| 3.1, 3.2 | sì |
| 4.1, 4.2, 4.3, 4.4 | sì; i cinque campi sono dati per riga |
| 4.6 | n/a: nessun conteggio su un gruppo |
| 4.7 | sì: fra Hume e Reichenbach il punto è se giustificare un'inferenza richieda di mostrare vera la sua conclusione; fra Arnauld e Descartes, se essere certi per percezione chiara presente abbia prima bisogno della regola; sono entrambe tesi su che cosa giustifichi, si argomentano e possono restare aperte. Accordo: Reichenbach accetta le due obiezioni di Hume; Descartes accetta le prime due tesi che Arnauld riporta |
| 4.8, 4.10 | n/a: pagina Markdown semplice, senza colore né impaginazione di stampa |
| 4.9 | sì: segno `+` sui quattro verdetti con una premessa ricostruita |
| 5.1 | revisione umana: ancora nessuna; agli autori non si può chiedere |
| 5.3 | sì |

## Come verificare

```
bash verify.sh                          # tutte le tabelle, fra cui quella di questa pagina
lean knowledge/snippets/A0156.lean      # una riga
lake build                              # l'intera libreria, Proofs/Knowledge/Classics.lean compreso
```
