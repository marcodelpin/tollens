[English](README.md) | **Italiano**

# Vaghezza - il paradosso del sorite

Stato dell'analisi: profondità 3: 5 righe, 2: 4 (criteri soddisfatti singolarmente, su 9 righe: fonte per ogni premessa 9, obiezioni e repliche 5, taratura su un risultato pubblicato 1); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/Vagueness/Sorites.lean`, un blocco per
riga (A0110-A0118); ogni riga ha uno snippet autonomo `vagueness/snippets/<id>.lean` e un controllo
negativo `vagueness/controls/<id>_control.lean`.

Il paradosso del mucchio: un chicco di grano non è un mucchio; aggiungere un solo chicco non
trasforma mai un non-mucchio in un mucchio; quindi nessun numero di chicchi è un mucchio. Il
predicato è vago ("mucchio", "calvo", "alto"): il suo confine è sfumato, e il passo da un valore al
successivo è troppo piccolo per contare (la TOLLERANZA del predicato). Qui il paradosso è scritto
prima come insieme classico di premesse, che Lean mostra INCONSISTENT; poi ogni risposta principale è
scritta come insieme ALTERNATIVO di premesse, con il suo verdetto, e con l'obiezione che incontra,
scritta anch'essa come insieme di premesse. La mappa delle risposte segue la voce "Sorites Paradox"
della Stanford Encyclopedia of Philosophy (SEP) (Hyde e Raffman, revisione sostanziale del 26 agosto
2025, letta per questa pagina). Un verdetto dice che cosa segue da quali premesse; non dice mai quale
risposta sia giusta.

## Numeri e scala

`n` conta i chicchi (un numero naturale); 10000 chicchi stanno per "chiaramente un mucchio". I punti
di taglio (5000), le regioni di confine e i contesti usati nei modelli sono illustrativi, non dati:
ogni affermazione generale è dimostrata per qualunque valore che soddisfi le condizioni dichiarate, e
i numeri compaiono solo nei controesempi. I gradi di verità (A0114, A0118) sono numeri interi su una scala
0..D, dove D significa "del tutto vero", perché il nucleo di Lean 4 non ha i numeri reali (vedere "Che
cosa il nucleo di Lean non può esprimere" più sotto).

## Gli insiemi di premesse

| id | insieme di premesse | verdetti | premessa che decide |
|----|---------------------|----------|---------------------|
| A0110 (era V1) | Classico: base (10000 chicchi sono un mucchio), tolleranza (se n + 1 chicchi sono un mucchio, lo sono anche n), "un solo chicco non è un mucchio" | INCONSISTENT nella forma condizionale (9999 premesse, una per passo), nella forma induttiva (una premessa universale) e nella forma negativa ("se n chicchi non sono un mucchio, non lo sono nemmeno n + 1"); CONSISTENT: ogni coppia delle tre affermazioni (minimamente inconsistente) | nessuna: la logica dice che un'affermazione deve cadere, non quale; ciascuna risposta qui sotto ne tiene due |
| A0111 (era V2) | Forma della linea di demarcazione: solo la base e "un solo chicco non è un mucchio" | VALID: esiste un n per cui n chicchi non sono un mucchio e n + 1 chicchi lo sono; VALID: la tolleranza è falsa | la bivalenza: la linea segue dal decidere ogni caso (`line_of_decidable`, senza `Classical.choice`); per un predicato qualunque serve il terzo escluso (`Classical.choice` nel rapporto sugli assiomi); rifiutare la tolleranza non richiede il terzo escluso |
| A0112 (era V3) | Epistemicismo: esiste un punto di taglio netto c (2 <= c <= 10000), di cui non conosciamo la posizione; la conoscenza ha un margine d'errore e >= 1 | CONSISTENT: base, chicco singolo e tolleranza in ogni n tranne n = c - 1; VALID: "se si SA che n + 1 chicchi sono un mucchio, n chicchi sono un mucchio" (un principio di tolleranza vero sulla conoscenza); VALID: il punto di taglio non è mai conosciuto; INCONSISTENT (l'obiezione): il significato sopravviene sull'uso + l'uso non distingue mai n da n + 1 + base + chicco singolo | il margine d'errore (e >= 1; con e = 0 il punto di taglio potrebbe essere conosciuto); contro l'obiezione: se l'uso distingua qualche n da n + 1 |
| A0113 (era V4) | Supervalutazionismo: un'affermazione è vera quando è vera in ogni precisazione ammissibile (punti di taglio lo..hi, 2 <= lo < hi <= 10000) | VALID: il modus ponens conserva la super-verità (la validità resta classica); CONSISTENT, per ogni regione di questo tipo: base e chicco singolo super-veri, tolleranza universale super-falsa, "esiste un ultimo non-mucchio" super-vera, ma nessuna sua istanza super-vera, nessun singolo condizionale di tolleranza super-falso, un n di confine né super-vero né super-falso come mucchio; INCONSISTENT (l'obiezione): + "un esistenziale vero ha un'istanza vera"; VALID: "sicuramente un mucchio" ha una sua linea netta (hi - 1 / hi) | la regione ha più di un punto (lo < hi); contro l'obiezione: la proprietà del testimone per la super-verità |
| A0114 (era V5) | Gradi di verità: implicazione di Łukasiewicz min(D, D - a + b), negazione D - a, disgiunzione max, grado di "n chicchi sono un mucchio" min(n - 1, D) | calcolato per ogni D >= 2: D + 1 chicchi sono del tutto un mucchio e un solo chicco del tutto non lo è (il modello a gradi pone la base a D + 1 chicchi, non ai 10000 chicchi fissati nel sorite classico: sulla scala D = 10000, 10000 chicchi hanno grado 9999), ogni condizionale di tolleranza ha grado almeno D - 1, esattamente D - 1 a un chicco; VALID: con il solo D designato, il modus ponens lo conserva (il sorite è valido e non corretto); VALID: la conclusione del modus ponens perde al più ciò che manca al condizionale; INVALID con la validità come "conservare il grado minimo delle premesse" (controesempio, D = 100); calcolato (l'obiezione): il terzo escluso ha grado 50 su 100 a 51 chicchi | la definizione di validità (valore designato contro grado minimo delle premesse) |
| A0115 (era V6) | Contestualismo: "mucchio" è valutato in un contesto (un punto di taglio), ogni premessa di tolleranza nel proprio contesto, la coppia n, n + 1 considerata insieme | VALID: ogni istanza della tolleranza è vera in qualche contesto ammissibile; INVALID: l'argomento con contesti che cambiano (controesempio: base, ogni premessa vera nel suo contesto, conclusione falsa); INCONSISTENT (l'obiezione di Stanley): un solo contesto per tutta la catena riporta il paradosso | se un solo contesto governi tutta la catena (Stanley 2003 dice di sì, Raffman 2005 di no) |
| A0116 (era V7) | Nichilismo: il sorite negativo è corretto, "mucchio" non si applica a nulla | VALID: dal chicco singolo e dalla tolleranza verso l'alto, nessun numero di chicchi da 1 in su è un mucchio; CONSISTENT: il predicato vuoto soddisfa la tolleranza nei due sensi e il chicco singolo, e falsifica la base; INCONSISTENT: accettare insieme il sorite positivo e quello negativo | la base (10000 chicchi sono un mucchio), che il nichilismo rifiuta |
| A0117 (era V8) | Calibrazione, forma generale: sopravvenienza (un attributo pi su un insieme X), tolleranza (ogni elemento ha un intorno su cui pi è costante), connessione (catene finite di intorni che si sovrappongono), pi a diverso da pi b | INCONSISTENT: Teorema 1.3 di Dzhafarov 2019 (la connessione esclude la tolleranza); INCONSISTENT: Teorema 1.5 (nello spazio indotto da pi, elementi con attributi diversi non sono connessi); VALID: il mucchio come caso particolare (intorno di n = {n, n + 1}) | la tolleranza; vedere la nota di calibrazione qui sotto |
| A0118 (era V9) | Collegamento con l'aborto: l'argomento del continuo sui giorni di sviluppo, e il gradualismo letto come gradi | INCONSISTENT: il neonato (giorno 270) ha diritto alla vita + un giorno in meno non lo toglie mai + l'embrione al giorno 1 non ne ha; VALID, calcolato: con status min(d, N), ogni condizionale giorno per giorno ha grado almeno N - 1 sulla scala 0..N, esattamente N - 1 al giorno 0, del tutto vero dal giorno N in poi | la tolleranza giorno per giorno; vedere la sezione sul collegamento qui sotto |

### Le premesse in parole e le loro fonti

- **Base, chicco singolo, tolleranza (A0110, A0111, A0116)**: le tre affermazioni del paradosso come le dà la
  sezione 2 della SEP (forme condizionale, per induzione matematica e della linea di demarcazione; la
  "marcia forzata" non è formalizzata). La base è una stipulazione (10000 chicchi), il chicco singolo
  un fatto sulla parola, la tolleranza il principio che dà forza al paradosso.
- **Punto di taglio netto e margine d'errore (A0112)**: epistemicismo (Williamson 1994, Sorensen 1988,
  Graff 2000), con il principio del margine d'errore nella forma della sezione 3.2 della SEP ("If x
  and y differ incrementally on a decisive dimension and x is known to be Phi ..., then y is Phi").
  L'obiezione ("che cosa potrebbe fissare il punto di taglio?") e la risposta di Williamson (il
  significato sopravviene sull'uso) vengono dalla stessa sezione; la premessa che l'uso non separi
  mai n da n + 1 è del critico.
- **Super-verità (A0113)**: Fine 1975, Keefe 2000 come riportati nella sezione 3.3.1 della SEP: "a
  sentence is super-true (-false) just in case it is true (false) on every admissible
  precisification", e, del sorite condizionale, "some conditional premise fails to be true; though,
  admittedly, none is false". L'obiezione della proprietà del testimone e la vaghezza di ordine
  superiore vengono dalla stessa sezione e dalla 3.3.3; il metalinguaggio vago di Tye (1994) è la
  replica non formalizzata.
- **Gradi (A0114)**: Goguen 1969, Machina 1976, Hyde 2008, Smith 2008 come riportati nella sezione 3.3.3
  della SEP; i connettivi di Łukasiewicz come definiti nella voce SEP "Fuzzy Logic" (Cintula,
  Fermüller, Noguera, revisione dell'11 novembre 2021): implicazione min{1, 1 - x + y}, negazione
  1 - x, disgiunzione max{x, y}, qui moltiplicati per D. Il limite alla perdita (A0114) è una proprietà
  di questi connettivi, dimostrata qui; non è preso da una fonte.
- **Contesti (A0115)**: Kamp 1981, Raffman 1994 e 2005, Stanley 2003 come riportati nella sezione 3.3.4
  della SEP. Un contesto è modellato come un punto di taglio; i contesti di Kamp sono insiemi di
  enunciati accettati (vedere più sotto).
- **Nichilismo (A0116)**: Unger 1979, Wheeler 1979 e l'obiezione "delle coppie", sezione 3.4 della SEP.
- **V-spazi (A0117)**: Dzhafarov e Dzhafarov 2010 (Theoria 76), come riformulati in Dzhafarov 2019
  (Definizione 1.2, Teoremi 1.3 e 1.5).
- **Sviluppo (A0118)**: le premesse delle righe A0010-A0012 di `abortion/POSITIONS.md` e di
  `Debates/Abortion/Phase2Gradualism.lean`; il giorno 270 per il neonato e il giorno 1 per l'embrione
  sono illustrativi. Righe e file sono in tollens-debates (vedere sotto).

Tranne Dzhafarov 2019 e le due voci della SEP, le opere citate sopra NON sono state lette per questa
pagina: le loro posizioni sono riprese come le riporta la voce della SEP.

## Calibrazione

- **Dzhafarov 2019** (D. D. Dzhafarov, "A note on the reverse mathematics of the sorites", The Review
  of Symbolic Logic 12 (2019) 30-36; letto nella versione arXiv 1610.00213v1). A0117 riproduce entrambi
  i teoremi che l'articolo analizza: il Teorema 1.3 (a, b connessi con pi(a) diverso da pi(b)
  escludono la tolleranza) e il Teorema 1.5 (nel V-spazio indotto da pi non sono connessi).
  **Concorda.** Il risultato dell'articolo riguarda la forza dimostrativa: il Teorema 1.3 è
  equivalente ad ACA0 su RCA0 (il suo Teorema 2.4), il Teorema 1.5 è dimostrabile in RCA0 (il suo
  Teorema 2.5). Lean non misura la forza in senso di matematica inversa, e quell'equivalenza NON è
  riprodotta. Ciò che Lean mostra va nella stessa direzione: la dimostrazione di 1.3 deve scegliere un
  ricoprimento a partire dalla tolleranza enunciata come "ogni x ha un intorno" (`Classical.choice`
  nel rapporto sugli assiomi), la dimostrazione di 1.5 usa l'unico ricoprimento che lo spazio indotto
  fornisce (senza `Classical.choice`). Nota: la conclusione della versione arXiv nomina le due
  implicazioni nell'ordine opposto rispetto al suo abstract e alla sua Sezione 2; questa pagina segue
  la Sezione 2 (i teoremi e le loro dimostrazioni).
- **SEP, "Sorites Paradox"** (informale, ma ogni affermazione è abbastanza precisa da essere
  verificata). Riprodotto: le forme classiche sono valide e l'insieme di premesse inconsistente (A0110,
  A0111); il supervalutazionismo rende falsa la premessa universale di tolleranza mentre nessun singolo
  condizionale è falso, e rende vera la conclusione della linea di demarcazione senza alcuna istanza
  vera (A0113); con il solo valore massimo designato la teoria dei gradi dà un sorite valido e non
  corretto, con la definizione di Machina uno invalido (A0114); la premessa universale di Kamp fallisce
  benché ogni istanza valga nel suo contesto (A0115); il sorite positivo e quello negativo non possono
  essere entrambi corretti (A0116). **Concorda** su ogni affermazione verificata.

## Che cosa il nucleo di Lean non può esprimere fedelmente

- **Gradi a valori nel continuo.** Il nucleo di Lean 4 non ha i numeri reali. A0114 e A0118 usano una scala
  di Łukasiewicz finita 0..D. Alcune affermazioni sono dimostrate per ogni D >= 2 (il modello a gradi,
  il modus ponens che conserva D, il limite di perdita); altre su una sola scala fissata (il
  controesempio di Machina e il grado del terzo escluso, entrambi sulla scala 100). Letta come 0, 1/D,
  ..., 1, una catena finita di Łukasiewicz è una sottoalgebra di quella a valori nel continuo su
  [0, 1], quindi un controesempio o un grado calcolato su una scala finita lo è anche nel continuo.
  Un'affermazione su ogni grado a valori reali non è dimostrata qui, e le affermazioni che richiedono
  la densità (un grado fra due gradi qualunque) non sono enunciate.
- **Vaghezza di ordine superiore e metalinguaggio vago.** Ogni modello costruito in Lean ha confini
  netti, a ogni livello: A0113 mostra che "sicuramente un mucchio" ha una sua linea netta. La replica che
  il metalinguaggio sia esso stesso vago (Tye 1994), e i concetti "senza confini" di Sainsbury, non si
  possono scrivere in una teoria la cui semantica è classica e netta. L'obiezione è formalizzata;
  quella replica no.
- **I contesti di Kamp e la dinamica di Raffman.** A0115 modella un contesto come un punto di taglio. I
  contesti di Kamp sono insiemi di enunciati accettati con una condizione di coerenza sul quantificatore
  universale, che richiede una sintassi degli enunciati dentro Lean (fattibile, non fatto qui); il
  "backward spread" di Raffman è un'affermazione sulle disposizioni dei parlanti, un'ipotesi
  empirica, non una premessa che la logica possa verificare.
- **Risposte intuizioniste.** A0111 mostra dove entra il terzo escluso (il passaggio da "non ogni passo
  è tollerante" a "un passo che fallisce"). Che l'intuizionista non possa derivare la linea
  richiederebbe un modello della logica intuizionista (per esempio un modello di Kripke) costruito
  dentro Lean; non fatto.
- **Letture paraconsistenti** (LP, Ripley 2005, Weber 2010): esprimibili come modello a livello
  dell'oggetto, come nella riga A0058 delle argomentazioni classiche, ma non fatte qui per il sorite.

## Collegamento con il dominio dell'aborto

Le righe A0010-A0012 e i file nominati qui sono in [tollens-debates](https://github.com/marcodelpin/tollens-debates); i percorsi sono relativi alla sua radice.

L'argomento del continuo sullo sviluppo ha la struttura di tolleranza del sorite: un giorno di
sviluppo in meno "non fa mai" la differenza. A0118 lo scrive come A0110 sui giorni: neonato protetto, un
giorno in meno non toglie mai la protezione, embrione al giorno 1 non protetto: INCONSISTENT. Ogni
posizione di `abortion/POSITIONS.md` che tiene i due verdetti estremi rinuncia alla tolleranza
giorno per giorno, in uno dei modi elencati sopra:

- **A0010** (la nascita come linea), **A0011** (la vitalità come linea) e il teorema **M4**
  (`Debates/Abortion/Phase2Criteria.lean`: una soglia su una proprietà graduale è fissata dal numero
  scelto) tracciano una linea netta: la mossa dell'epistemicismo (A0112) o di una singola precisazione
  (A0113). I loro verdetti là (G2, Abortion.C3) vengono da un'altra premessa, lo status intrinseco, non
  dalla tolleranza.
- **A0012** (gradualismo) è la risposta per gradi (A0114): lo status cresce a piccoli passi, quindi ogni
  condizionale giorno per giorno è quasi vero, non del tutto vero. Il modello indicato nella colonna
  del prezzo di A0012, status min(giorno, N), è quello che A0118 calcola. **G1** (crescita stretta contro pari
  protezione dei nati) e **G2** (crescita che si ferma alla nascita contro status intrinseco) sono i
  costi degli altri due punti in cui fermare la crescita; **G3** (meno status, meno giustificazione
  richiesta) è la conclusione della lettura per gradi.

Il collegamento è formale, non morale: mostra quale premessa del sorite ciascuna posizione
sull'aborto rifiuta, non quale posizione sia giusta.

## Come verificare

```
bash verify.sh                        # tutte le tabelle, fra cui quella della vaghezza
lean vagueness/snippets/A0110.lean       # una riga
lake build                            # l'intera libreria, compreso Proofs/Vagueness/Sorites.lean
```
