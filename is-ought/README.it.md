[English](README.md) | **Italiano**

# Essere e dover essere - il paragrafo di Hume, la replica di Reid e un teorema di barriera

Stato dell'analisi: profondità 3: 3 righe (criteri soddisfatti singolarmente, su 3 righe: fonte per ogni premessa 3, obiezioni e repliche 3, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/IsOught/Hume.lean`, un blocco per riga
(A0149-A0151); ogni riga ha uno snippet autonomo `is-ought/snippets/<id>.lean` e un controllo negativo
`is-ought/controls/<id>_control.lean`.

Solo core di Lean 4 (versione fissata in `lean-toolchain`). Guida al metodo v8. Livello di ricerca: 1 (ogni fonte qui sotto è stata aperta,
oppure è indicata come non letta). Il paragrafo di Hume, il passo di Reid che gli risponde e le
sezioni di Restall e Russell usate qui sono stati letti per intero; due repliche molto note, Prior 1960 e
Searle 1964, non sono state ottenute, perciò non hanno né riga né verdetto.

Nell'ultimo paragrafo di Treatise 3.1.1 Hume osserva che gli autori di sistemi morali passano da
proposizioni unite da "è" a proposizioni unite da "deve" senza darne ragione, e aggiunge che "sembra
del tutto inconcepibile" come questa nuova relazione possa essere dedotta da altre "interamente
diverse". Ne trae due conseguenze: l'attenzione a questo passaggio "sovvertirebbe tutti i sistemi
volgari di moralità", e ci fa vedere che la distinzione tra vizio e virtù "non è fondata soltanto
sulle relazioni degli oggetti, né è percepita dalla ragione" (traduzioni di questa pagina). Le righe
qui sotto separano il passaggio dalle conseguenze. Un verdetto dice che cosa segue da quali premesse;
non dice mai quale parte abbia ragione.

## Come leggere questa pagina

- `IO1`, `IO2`, `IO3`: i teoremi di A0149, A0150 e A0151, nell'ordine della pagina. I numeri con la F
  sono fonti.
- VALIDO significa "segue dalle premesse", non "vero". INVALIDO significa che le premesse possono valere
  mentre la conclusione cade; la prova è un contromodello. INCONSISTENTE significa che le tesi insieme
  implicano il falso; non dice quale vada abbandonata.
- `[moral premise]` (premessa morale), `[definition]` (definizione), `[inference rule]` (regola di
  inferenza), `[Hume's premise]`, `[Reid's premise]`: il genere o il sostenitore di una premessa, nei
  commenti degli snippet. `[fact, stipulated]`: un fatto assunto dal caso, non affermato da questa pagina.
- RICOSTRUITA (RECONSTRUCTED nei commenti): aggiunta da questa pagina perché l'argomento segua; nessuna
  fonte la enuncia in quelle parole. Un verdetto che poggia su una premessa simile porta il segno `+`.
- Un testimone è un modello in cui tutte le premesse di un teorema VALIDO valgono insieme, così che il
  verdetto non poggi su premesse che si contraddicono.

## Gli insiemi di premesse

| id | argomento | verdetto (Lean) | premessa che decide |
|----|-----------|-----------------|---------------------|
| A0149 | Hume 1740, Treatise 3.1.1.27: dall'esistenza di un Dio e da un'osservazione sulle faccende umane a "quest'atto si deve compiere" | INVALIDO dai soli fatti: gli stessi due fatti sullo stesso atto sono compatibili con il suo essere un atto che si deve compiere e con il suo non esserlo (`IO1_facts_alone_countermodel`); VALIDO con la premessa ponte dichiarata, segno `+` (`IO1_with_bridge`) | la premessa ponte "se esiste un Dio, ogni atto con la caratteristica osservata si deve compiere", premessa morale RICOSTRUITA qui; la replica di A0150 dice da dove possono venire premesse simili |
| A0150 | Reid 1788, saggio V, capitolo VII, replica alla richiesta di Hume di una ragione per cui il "deve" sarebbe dedotto da altre relazioni; applicata qui alla seconda conseguenza che Hume trae, cioè che vizio e virtù non sono percepiti dalla ragione | VALIDO: la conclusione di Hume dalle sue premesse, segno `+` (`IO2_hume_not_by_reason`); INVALIDO: la stessa conclusione senza la premessa su ciò che la ragione scopre (`IO2_first_principles_countermodel`); VALIDO: la conclusione di Reid, che le verità morali sono percepite dalla ragione, dalle sue premesse, segno `+` (`IO2_reid_by_reason`); INCONSISTENTE: le tre premesse di Hume con un primo principio della morale evidente di per sé, segno `+` (`IO2_where_they_part`); per i due autori si usa un solo senso di "ragione"; secondo Reid quello di Hume è più ristretto | `twoKinds`, cioè che la ragione scopre soltanto relazioni, materie di fatto e ciò che se ne deduce, che Hume enuncia senza l'ultima clausola e con cui la replica è incompatibile; `selfEvident`, cioè che i primi principi della morale sono percepiti senza deduzione, che Reid enuncia e le premesse di Hume escludono |
| A0151 | Restall e Russell 2010, risposta all'obiezione che la logica stessa passi dall'"è" al "deve": enunciati classificati secondo ciò che accade quando un modello è esteso con altri mondi | VALIDO: il teorema di barriera (`IO3_barrier`); VALIDO: nessun insieme di enunciati di fatto che possano essere veri insieme implica un enunciato di dovere (`IO3_facts_never_give_ought`); VALIDO senza premesse: l'enunciato misto "fatto, oppure dovere" non è né conservato né fragile (`IO3_mixed_outside_barrier`), e l'enunciato ponte "se fatto, allora dovere" non è un enunciato di fatto (`IO3_bridge_not_factual`) | le definizioni di "enunciato di fatto" e di "fragile", e la condizione che le premesse possano essere vere insieme; la definizione di modello porta un'altra condizione, che almeno un mondo sia ideale |

### Le premesse in parole e le loro fonti

- **I fatti e il ponte (A0149)**: Hume 1740 (F0178), 3.1.1.27, nomina i due punti di partenza,
  l'esistenza di un Dio e le osservazioni sulle faccende umane; entrambi sono assunti dal caso. Non
  nomina alcun ponte: la premessa ponte è RICOSTRUITA, la più semplice che renda valido il passaggio.
  Altri ponti andrebbero altrettanto bene; la riga non dice che questo sia il ponte di qualche autore.
- **Le premesse di Hume (A0150)**: `twoKinds` è 3.1.1.18 (F0178): le operazioni dell'intelletto umano si
  dividono in due generi, il confronto delle idee e l'inferenza delle materie di fatto, e non ce n'è una terza;
  la clausola "e ciò che se ne deduce" è RICOSTRUITA: concede alla ragione più di quanto dicano le parole di
  Hume, ed è il motivo per cui serve `noDeduction`; `newRelation` è
  3.1.1.26 e 3.1.1.27, dove la morale non consiste in alcuna materia di fatto che l'intelletto possa
  scoprire (Hume aggiunge che il vizio è una materia di fatto come oggetto del sentimento, non della
  ragione) e il "deve" è una
  relazione "interamente diversa" dalle altre; `noDeduction` è 3.1.1.27, enunciata là come ciò che
  "sembra del tutto inconcepibile" e qui senza il "sembra".
- **Le premesse di Reid (A0150)**: Reid 1788 (F0179), saggio V, capitolo VII: i primi principi della morale
  non sono deduzioni; sono evidenti di per sé, e la loro verità, come quella di altri assiomi, è
  percepita senza ragionamento né deduzione; le verità morali non evidenti di per sé sono dedotte non da
  relazioni del tutto diverse, ma dai primi principi della morale. Che questo sia opera della
  ragione si ricava da una riga poco più avanti: è con la ragione che giudichiamo ciò che dobbiamo fare, come ciò che dobbiamo
  credere. Da qui `selfEvident` e `deduced`;
  `carries`, cioè che la deduzione trasporti dalla premessa alla conclusione ciò che la ragione
  percepisce, è RICOSTRUITA.
- **Conservato, fragile, enunciato di fatto, mondo ideale (A0151)**: Restall e Russell 2010 (F0180),
  Definizioni 3 e 4, Teorema 5 e sezione 5.4, prima versione della legge di Hume. I modelli qui sono una
  sottoclasse dei loro: i mondi ideali sono gli stessi visti da ogni mondo. Un contromodello nella
  sottoclasse è un contromodello nell'intera classe. "Enunciato di fatto" è qui più ristretto del loro
  "normativamente particolare": è un enunciato la cui verità dipende dai soli fatti del mondo attuale.
  Le premesse dei teoremi sono `satisfiable` (le premesse possono essere vere insieme), `preserved`
  (conservato), `fragile`, e `factual` (ogni premessa è un enunciato di fatto).

### Testimoni

- A0149: `IO1_bridge_model`, un solo atto, tutte e tre le premesse vere.
- A0150: `IO2_hume_model` per le premesse di Hume, con due tesi morali presenti; per le premesse di Reid
  il contromodello `IO2_first_principles_countermodel`, che le soddisfa tutte e concede a Hume anche
  `newRelation` e `noDeduction`.
- A0151: `IO3_fact_ought_model`, un enunciato di fatto come premessa e un enunciato di dovere come
  conclusione.

## A che cosa risponde ogni riga

**A0149.** *Domanda*: i fatti elencati da Hume stabiliscono che cosa si deve fare? *Argomento*: due fatti,
poi un "deve"; il secondo teorema aggiunge il ponte. *Mostra*: senza una premessa che contenga un
"deve", gli stessi fatti stanno con entrambe le risposte; con il ponte il passaggio segue, e poggia su
due fatti assunti e su una premessa morale ricostruita (segno `+`). *Resta aperto*: se qualche ponte sia
vero, e come lo si conoscerebbe. I sistemi descritti da Hume possono avere un ponte e tacerlo; egli chiede
che il passaggio sia osservato e spiegato, e che se ne dia una ragione. Dichiarare il ponte soddisfa solo
il primo punto: non lo spiega e non lo giustifica.

**A0150.** *Domanda*: se nessun "deve" è dedotto da un "è", ne segue che la ragione non percepisca il giusto
e l'ingiusto? *Argomento*: le tre premesse di Hume da una parte, le tre di Reid dall'altra. *Mostra*:
ogni conclusione segue dalle proprie premesse; Reid concede che i primi principi della morale non siano
dedotti da altro, perciò respinge la richiesta di Hume di una ragione per il passaggio di A0149 (sarebbe
chiedere una ragione di ciò che non esiste), e le due parti si dividono su `twoKinds` contro `selfEvident`.
Reid in questo brano non discute `twoKinds`. Lean mostra che deve cadere se si
tengono `selfEvident`, `newRelation` e `noDeduction` e se qualche primo principio è una tesi morale; non
dice a quale rinunciare. *Resta aperto*: se qualche principio morale sia evidente di per sé (la replica ne ha bisogno), e
se la ragione abbia soltanto le due operazioni elencate da Hume (la sua conclusione ne ha bisogno).
Hume argomenta a favore delle sue premesse nel resto di 3.1.1; quegli argomenti non sono formalizzati.

**A0151.** *Domanda*: "nessun dovere da un essere" è una verità della logica? *Argomento*: un enunciato è
conservato se resta vero quando si aggiungono mondi, fragile se, ogni volta che è vero, qualche aggiunta lo rende falso;
i fatti sono conservati, "deve essere che p" è fragile, perché si può aggiungere un mondo ideale senza p.
*Mostra*: per enunciati classificati così la barriera è un teorema, e poggia solo su definizioni. *Resta
aperto*: se la classificazione colga ciò che Hume intende con "è" e "deve"; vedere la sezione seguente.

## Che cosa può e che cosa non può stabilire una lettura puramente logica

**Il caso di Prior.** Restall e Russell riportano un dilemma di Prior 1960 (F0181, qui non letto). Da un fatto A
qualsiasi la logica dà "A, oppure B deve essere", qualunque cosa sia B. Da "A, oppure B deve essere" insieme a
"non A", la logica dà "B deve essere". Se l'enunciato misto conta come enunciato di dovere, il primo passo
va dall'"è" al "deve"; se conta come enunciato di fatto, lo fa il secondo. Perciò nessuna divisione di
tutti gli enunciati in due generi, con "non A" dalla parte di A, conserva la legge senza eccezioni.

**Che cosa stabilisce la logica.** A0151 dà una legge che sopravvive al caso, perché usa tre generi:
l'enunciato misto non sta da nessuna delle due parti, e la legge non ne parla. Restano fuori anche le
premesse che si contraddicono, poiché implicano ogni enunciato, compresi quelli di dovere. E un ponte
"se A, allora B deve essere" non è un enunciato di fatto in questa classificazione: aggiungerlo come
premessa porta l'argomento fuori dalla legge, e per questo A0149 con il suo ponte non ne è un'eccezione.

**Che cosa la logica non stabilisce.** Che il primo passo del caso di Prior sia valido non dà a nessuno una
ragione per fare qualcosa: "A, oppure B deve essere" è vero perché è vero A. La logica non dice se un
ponte sia vero, se sia conosciuto dalla ragione (A0150), o se un ponte possa valere per il solo
significato delle parole.

**La promessa di Searle.** Quest'ultima domanda è quella posta da Searle 1964 (F0182, qui non letto), del quale
si riferisce comunemente che passi da "Jones ha pronunciato certe parole" a "Jones deve pagare" attraverso
l'istituzione del promettere. Nei termini di questa pagina un argomento simile ha bisogno di ponti come "chi promette si
trova sotto un obbligo"; risponde a Hume se essi sono veri per il significato di "promessa", ed è un caso
di A0149 con un ponte morale se non lo sono. Non si dà alcun verdetto, perché il testo non è stato letto.

## Il ruolo di ponte in altri domini

In queste righe già esistenti una `[moral premise]` fa il lavoro del ponte di A0149: unisce una premessa
di fatto, a volte insieme a premesse morali, a un verdetto su un atto o a uno status morale. Le condizioni
sono qui abbreviate. Controllate negli snippet; là non cambia nulla.
Le righe sono nel repository [tollens-debates](https://github.com/marcodelpin/tollens-debates).

- Aborto: A0001 (`qualifiedNorm`: da "uccide un innocente" e "non è necessario per salvare una vita" a "non è
  lecito").
- Fine vita: A0119 (P5 e M1: da "uccide" a "non è lecito"; `request`, dall'altra parte, da "uccide su
  richiesta" a "è lecito"), A0120 (`refusal`), A0121 (`doubleEffect`, `ddeSide`), A0122 (`complicity`,
  `autonomy`).
- Etica animale: A0136 e A0142 (lo status esattamente quando una capacità raggiunge una soglia), A0140 (lo
  stesso con la capacità potenziale).

L'elenco mostra un ruolo, non un difetto: in ogni riga la premessa è dichiarata, da entrambe le parti
allo stesso modo.

## Confronto con un'altra formalizzazione

Il file `Ought.lean` di https://github.com/rravvenu-bot/Lean-PHI (cartella `LeanPhi/Hume/`) è stato letto dopo aver
scritto gli enunciati qui sopra; nulla ne è stato copiato.

- **Accordo.** Il suo `bareFacts` dice che una condizione sui soli fatti ammette due valutazioni opposte dello
  stesso caso, il punto di A0149. Il suo `earlierFork` ricava "non dalla ragione" dalla divisione di Hume in
  due operazioni e dall'esclusione di entrambe, la struttura di `IO2_hume_not_by_reason`, dove l'essere
  dedotto da un fatto è un terzo caso, escluso da una premessa propria.
- **Differenza.** Svolge un esempio simile a una promessa con due ponti, dalle parole alla promessa e dalla
  promessa a ciò che è dovuto, e mostra che nessuno dei due si può togliere; questa pagina non dà una riga a
  quell'esempio (vedere "La promessa di Searle"). Non ha un corrispettivo della replica di
  Reid né del teorema di barriera. Non si è trovato alcun disaccordo su un verdetto.

## Che cosa Lean core non può esprimere fedelmente

- **"Deduzione" in Hume.** A0150 tratta "dedotto da" come una relazione tra singole tesi, non definita; la
  parola di Hume può coprire ogni inferenza, non solo quella logica. La deduzione da un principio insieme
  a dei fatti è scritta come deduzione dal principio.
- **"Percepito dalla ragione".** È un solo predicato per entrambi gli autori. Nello stesso capitolo Reid
  scrive che Hume, quando l'abitudine non lo porta a parlare senza accorgersene della ragione come gli altri
  uomini, limita quella parola al solo potere di giudicare in materie puramente speculative. Se ha ragione, l'inconsistenza di `IO2_where_they_part` riguarda in parte la parola "ragione".
- **Altre letture del paragrafo.** Secondo alcune letture Hume chiede soltanto una spiegazione e non nega
  che la si possa dare. A0149 si accorda anche con quella lettura; `noDeduction` in A0150 no.
- **Il dovere.** "Deve" in A0151 è la verità in ogni mondo ideale, detta di stati di cose; i doveri di una
  persona verso un'altra non sono modellati.

## Fonti

- F0178: Hume 1740, A Treatise of Human Nature, 3.1.1, paragrafi 18, 26 e 27; letto in
  https://davidhume.org/texts/t/3/1/1
- F0179: Reid 1788, Essays on the Active Powers of Man, saggio V, capitolo VII; il passo che cita il
  paragrafo di Hume e gli risponde, letto nell'edizione del 1843,
  https://archive.org/details/essaysontheactiv00reiduoft
- F0180: Restall e Russell 2010, "Barriers to Implication", in Pigden (a cura di), Hume on Is and Ought, 243-259;
  letto nella copia aperta degli autori,
  https://consequently.org/papers/barriers.pdf; le pagine della versione a stampa non sono state confrontate.
- F0181: Prior 1960, "The Autonomy of Ethics", Australasian Journal of Philosophy 38, 199-206. Non letto: nessuna
  copia aperta registrata per il suo DOI in un indice ad accesso aperto; è dietro l'accesso dell'editore.
- F0182: Searle 1964, "How to Derive 'Ought' from 'Is'", The Philosophical Review 73, 43-58. Non letto: nessuna
  copia aperta registrata per il suo DOI, nessuna tra le istantanee web provate; la ristampa in Hudson (a
  cura di), The Is-Ought Question, su archive.org richiede un prestito.

## Lista di controllo (guida al metodo v8, regola 5.3)

| regola | risposta |
|---|---|
| 1.1, 4.11 | sì: i passi usati sono nominati e sono stati letti per intero |
| 1.2 | n/a: le unità sono citate con i numeri di paragrafo di Hume |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: testi pubblicati, nessuna discussione |
| 1.4 | in parte: nessun interesse dell'analista è stato dichiarato; formalizzazione e testo sono stati scritti con l'assistenza dell'IA |
| 2.1 | sì: ogni posizione cita l'id della sua fonte |
| 2.2, 2.3 | sì: ogni premessa ha un'etichetta, ogni premessa aggiunta è segnata RICOSTRUITA |
| 2.4 | sì: le letture sono nominate in "Che cosa Lean core non può esprimere fedelmente"; una sola è formalizzata |
| 2.6 | n/a: nessuno studio è usato |
| 2.7, 2.8 | n/a: i soli fatti sono assunti dal caso |
| 2.9, 2.10 | sì: livello di ricerca 1; due fonti non lette, con ciò che si è tentato |
| 3.1, 3.2 | sì |
| 4.1, 4.2, 4.3, 4.4 | sì; i cinque campi sono dati per riga |
| 4.6 | n/a: non si afferma alcun conteggio su un gruppo |
| 4.7 | sì: A0150 nomina il punto di disaccordo, `twoKinds` contro `selfEvident`; è una tesi sulla ragione, si argomenta e può restare aperta |
| 4.8, 4.10 | n/a: semplice pagina Markdown, senza colori né impaginazione per la stampa |
| 4.9 | sì: segno `+` sui quattro verdetti con una premessa o clausola ricostruita |
| 5.1 | revisione umana: nessuna per ora; gli autori non possono essere interpellati, o non lo sono stati |
| 5.3 | sì |

## Come verificare

```
bash verify.sh                          # tutte le tabelle, fra cui quella su essere e dover essere
lean is-ought/snippets/A0150.lean       # una riga
lake build                              # l'intera libreria, Proofs/IsOught/Hume.lean compreso
```
