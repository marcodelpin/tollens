[English](README.md) | **Italiano**

# Etica animale - l'argomento dei casi marginali

Stato dell'analisi: profondità 3: 6 righe, 2: 1 (criteri soddisfatti singolarmente, su 7 righe: fonte per ogni premessa 7, obiezioni e repliche 6, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Un dominio di Tollens (vedi `README.it.md` per il metodo e i tipi di verdetto). I percorsi sotto sono
relativi alla radice del repository. Lean: `Proofs/AnimalEthics/MarginalCases.lean`, un blocco per
riga (A0136-A0142); ogni riga ha uno snippet autonomo `animal-ethics/snippets/<id>.lean` e un
controllo negativo `animal-ethics/controls/<id>_control.lean`.

L'argomento dei casi marginali (Singer 1975, F0169, e 1993, F0170; il nome è di solito fatto
risalire a Narveson 1977, F0171) mette alla prova un criterio di status morale con il modo in cui una
proprietà è distribuita in una popolazione. Se lo status morale dipende da una proprietà P
(razionalità, autocoscienza, capacità di soffrire), e alcuni esseri umani hanno P nello stesso
grado di alcuni animali (i "casi marginali": nelle parole della Stanford Encyclopedia, F0167 sez.
1.3.1, "infants, children, people in comas"), allora o quegli esseri umani non hanno lo status o
quegli animali lo hanno. La dimostrazione (A0136) copre solo gradi uguali; per un essere umano con
un grado inferiore a quello dell'animale la stessa conclusione richiede una premessa ulteriore, che
lo status sia monotono in P, qui non formalizzata. L'argomento è scritto qui come insieme di premesse, poi ogni
risposta principale come insieme alternativo di premesse, con la premessa che la regge. La mappa
delle risposte segue le voci della Stanford Encyclopedia "The Moral Status of Animals" (F0167) e
"The Grounds of Moral Status" (F0168), entrambe lette per questa pagina. Un verdetto dice che cosa
segue da quali premesse; non dice mai quale premessa sia vera.

## Numeri e scala

`deg x` è il grado di P di un essere x, un numero intero su una scala dichiarata, e `t` una soglia
sulla stessa scala; `Status x` si legge "x ha lo status morale in questione" (per esempio il diritto
di non essere usato nella ricerca o ucciso per il cibo). Le affermazioni generali sono dimostrate per
ogni scala, ogni soglia e ogni essere che soddisfi le premesse dichiarate; i numeri compaiono solo
nei due modelli (A0136, A0137), dove sono illustrativi.

## Righe

| id | argomento | verdetto (Lean) | premessa che decide | fonte |
|----|-----------|-----------------|---------------------|-------|
| A0136 | L'argomento dei casi marginali: coerenza ("stesso grado di P, stesso status") e un essere umano con P nello stesso grado di un animale (`amc_dilemma`); un criterio "status esattamente quando P raggiunge t" (`amc_threshold_gives_consistency`) | VALIDO: per un essere umano e un animale con lo stesso grado, o l'essere umano non ha lo status o l'animale lo ha (`amc_dilemma`); VALIDO: un criterio a soglia sulla sola P dà la premessa di coerenza (`amc_threshold_gives_consistency`); senza coerenza la conclusione fallisce in un modello con due esseri (`amc_without_consistency_model`) | la coerenza; le risposte A0137, A0139 e A0140 la respingono ciascuna per la sola P, e A0141 la riformula contro di esse, in una forma ricostruita da Singer | F0169, F0170, F0171; F0167 sez. 1.3.1 |
| A0137 | Concezione per specie (norma della specie): status se il grado di P dell'essere OPPURE la norma della sua specie raggiunge t (`routes`), completata con la premessa RICOSTRUITA che queste siano le sole vie (`onlyRoutes`) (`kind_view_splits_equal_degree`, `kind_view_rejects_consistency`, `kind_view_protects_every_human`, `kind_view_model`) | VALIDO: con `routes` e `onlyRoutes`, un essere umano e un animale con lo stesso grado sotto t differiscono nello status quando solo la norma della specie umana raggiunge t (`kind_view_splits_equal_degree`); VALIDO: con le stesse premesse la concezione respinge la premessa di coerenza di A0136 (`kind_view_rejects_consistency`); VALIDO: da `routes` e `humanNorm` (la norma della specie umana raggiunge t), senza `onlyRoutes`, ogni membro della specie umana ha lo status, tramite il criterio della capacità radicale M5 del dominio aborto, importato (`kind_view_protects_every_human`); CONSISTENTE: un modello delle sue premesse, `onlyRoutes` compresa (`kind_view_model`) | la regola della specie (premessa di Cohen, `routes`): la norma della specie è una via sufficiente, non solo il grado individuale; negare lo status all'animale richiede `onlyRoutes`, aggiunta da questa formalizzazione e non attribuita a Cohen | Cohen 1986, F0172 (diritti per i membri di una specie i cui membri sono capaci di giudizio morale), e forse Scanlon 1998, F0174, come riportati in F0168 sez. 5.4 |
| A0138 | Obiezione di arbitrarietà alla concezione per specie: lo stesso individuo, con la propria P invariata e ancora membro della stessa specie, prima e dopo che cambia la norma della sua specie (i "Superchimps" di McMahan, come riportati in F0168 sez. 5.4) (`kind_view_status_moves_with_norm`, `kind_view_vs_own_properties`) | VALIDO: con la regola della specie (`routes2` dopo il cambiamento, `onlyRoutes1` prima) un essere con grado sotto t acquista lo status quando la norma della sua specie, sotto t prima, raggiunge t dopo (`kind_view_status_moves_with_norm`); INCONSISTENTE: la regola della specie, quel caso, e "lo status non cambia quando nulla cambia nell'essere" (`kind_view_vs_own_properties`) | la premessa che lo status dipende dall'essere stesso; chi difende A0137 la respinge | F0168 sez. 5.4 (Feinberg 1980, Sumner 1981, McMahan 2002, F0003, come riportati lì) |
| A0139 | Concezione relazionale: status se il grado di P raggiunge t OPPURE l'essere sta in una relazione (essere figlio di qualcuno) (`routes`), completata con la premessa RICOSTRUITA che queste siano le sole vie (`onlyRoutes`) (`relational_view_splits_equal_degree`, `relational_view_rejects_consistency`) | VALIDO: con `routes` e `onlyRoutes`, un essere umano e un animale con lo stesso grado sotto t differiscono nello status quando solo l'essere umano sta nella relazione (`relational_view_splits_equal_degree`); VALIDO: con le stesse premesse la concezione respinge la premessa di coerenza di A0136 (`relational_view_rejects_consistency`) | la regola relazionale (premessa di Kittay, `routes`): una relazione basta per lo status; la voce attribuisce a Kittay la relazione, e la via della capacità è l'altro disgiunto delle concezioni di F0168 sez. 5.5; negare lo status all'animale richiede `onlyRoutes`, aggiunta da questa formalizzazione e non attribuita a Kittay | Kittay 2005, F0173, come riportata in F0168 sez. 5.5; Nozick 1997 e forse Scanlon 1998, F0174, come riportati lì |
| A0140 | Risposta della potenzialità: status se il grado di P OPPURE il grado che l'essere può sviluppare senza perdere la propria identità raggiunge t (`routes`), con `onlyRoutes`, la metà necessaria della concezione come la enuncia F0168 sez. 5.2 (necessaria e sufficiente) (`potentiality_covers_infant`); la sua obiezione, un essere umano con una menomazione grave e permanente (`potentiality_vs_every_human`) | VALIDO: con `routes` e `onlyRoutes`, un neonato sotto t con quella potenzialità ha lo status, un animale con lo stesso grado senza di essa no (`potentiality_covers_infant`); INCONSISTENTE: `onlyRoutes`, una menomazione permanente sotto t, e "ogni essere umano ha lo status" (`potentiality_vs_every_human`) | la regola della potenzialità; contro di essa, la permanenza della menomazione (F0168 sez. 5.2: queste concezioni sono "underinclusive"); l'obiezione richiede `onlyRoutes`: la sola condizione sufficiente non esclude un'altra via per quell'essere umano | F0168 sez. 5.2 |
| A0141 | Una replica RICOSTRUITA da Singer alle concezioni per specie e relazionale: l'appartenenza alla specie non è una differenza moralmente rilevante; la premessa usata è che l'uguaglianza sulla P scelta dia lo stesso status (`singer_reply_vs_split_verdicts`) | INCONSISTENTE: la premessa `ownCapacities`, lo stesso grado, l'essere umano con lo status e l'animale senza (`singer_reply_vs_split_verdicts`) | `ownCapacities`, la premessa di coerenza di A0136 riformulata; è più forte del principio di Singer, l'eguale considerazione degli interessi, che secondo lui "may lead to different treatment and different rights" (F0175), quindi è una premessa di questa formalizzazione, non di Singer; i verdetti divisi di A0137 e A0139 la respingono | Singer 1974, F0175 ("The pattern is the same in each case", citato anche in F0167 sez. 1.1); Singer 1993, F0170, come riportato in F0168 |
| A0142 | Tra domini: la forma a soglia del criterio su P ("status esattamente quando P raggiunge t"), usata nel dominio aborto per negare lo status all'embrione precoce, applicata agli animali e al neonato (`same_threshold_both_domains`, `same_threshold_newborn`, con M1 del dominio aborto importato) | VALIDO: per P = senzienza, il criterio che nega lo status all'embrione lo concede, con la stessa P e la stessa t, a ogni animale il cui grado raggiunge t (`same_threshold_both_domains`); INCONSISTENTE: un criterio della stessa forma, un neonato sotto la sua t, e "il neonato ha lo status" (`same_threshold_newborn`) | la forma a soglia: una posizione che la mantiene per l'embrione con P = senzienza la mantiene per l'animale; il caso del neonato usa P = capacità cognitive sofisticate, e i due teoremi quantificano P e t separatamente, quindi applicare UN solo criterio ai tre casi richiede i tre casi su una sola scala, che nessuno dei due teoremi assume | F0167 sez. 1.4; F0168 sez. 5.1; dominio aborto, `Proofs/Abortion/Phase2Criteria.lean` (M1, M3) |

Come le righe stanno insieme. A0136 mostra che l'argomento ha bisogno esattamente di una premessa
contestata, la coerenza sulla sola P, e che un criterio "status esattamente quando P raggiunge t" la
fornisce. Le risposte A0137, A0139 e A0140 mantengono il verdetto sull'essere umano aggiungendo una
seconda via allo status (la norma della specie, una relazione, la potenzialità); le fonti di A0137 e
A0139 presentano la seconda via come sufficiente, e F0168 sez. 5.2 enuncia la concezione della
potenzialità come necessaria e sufficiente; per negare lo status all'animale ogni dimostrazione usa
anche la premessa che le due vie siano le sole (`onlyRoutes`), aggiunta da questa formalizzazione
per A0137 e A0139 e che per A0140 è la metà necessaria della concezione. Con essa,
ciascuna risposta dimostra che la coerenza sulla sola P cade; A0138 e la seconda metà di A0140 sono
obiezioni a due di quelle vie, ciascuna con la premessa che la regge; A0141 riformula la coerenza
come premessa sulle capacità proprie dell'essere, ricostruita da Singer e più forte del suo
principio di eguale considerazione, ed è quindi INCONSISTENTE con i verdetti divisi. Quale premessa
mantenere non è deciso qui.

Riuso del dominio aborto. La regola per specie di A0137 è il criterio della capacità radicale M5 di
`Proofs/Abortion/Phase2Criteria.lean` (la capacità di P radicata nella specie), e la metà
INCONSISTENTE di A0142 è M1 dello stesso file (un criterio attuale e un nato privo di P): entrambi
sono importati e applicati, non riscritti. La premessa di potenzialità del dominio aborto (A3 in
`Proofs/Abortion/Abortion.lean`) riguarda atti di uccisione, non una soglia di status, quindi A0140
enuncia una propria regola di potenzialità da F0168 sez. 5.2 e non la importa.

Ogni controllo negativo toglie o indebolisce la premessa nominata nel suo marcatore e la
dimostrazione fallisce; per A0136 il controllo afferma il dilemma per i due esseri di
`amc_without_consistency_model` e `decide` lo confuta. `bash verify.sh` li ricontrolla tutti.

## Fonti

- F0167: Lori Gruen, "The Moral Status of Animals", Stanford Encyclopedia of Philosophy (prima
  pubblicazione 2003, revisione sostanziale 12 agosto 2024),
  https://plato.stanford.edu/entries/moral-animal/. Letta (sez. 1.1, 1.3.1, 1.4).
- F0168: Agnieszka Jaworska e Julie Tannenbaum, "The Grounds of Moral Status", Stanford
  Encyclopedia of Philosophy (prima pubblicazione 2013, revisione sostanziale 3 marzo 2021),
  https://plato.stanford.edu/entries/grounds-moral-status/. Letta (sez. 5.1, 5.2, 5.4, 5.5).
- F0169: Peter Singer, Animal Liberation, 1975. Non letto per questa pagina.
- F0170: Peter Singer, Practical Ethics, 2a edizione, Cambridge University Press, 1993. Come
  riportato in F0168; non letto per questa pagina.
- F0171: Jan Narveson, "Animal Rights", Canadian Journal of Philosophy 7 (1977). Non letto per
  questa pagina; l'attribuzione del nome segue la ricostruzione usuale nella letteratura.
- F0172: Carl Cohen, "The Case for the Use of Animals in Biomedical Research", New England Journal
  of Medicine 315 (1986) 865-870. Come riportato in F0168 sez. 5.4; non letto per questa pagina.
- F0173: Eva Feder Kittay, "At the Margins of Moral Personhood", Ethics 116 (2005) 100-131. Come
  riportato in F0168 sez. 5.5; non letto per questa pagina.
- F0174: T. M. Scanlon, What We Owe to Each Other, Harvard University Press, 1998. Come riportato in
  F0168 sez. 5.4 e 5.5 ("possibly"); non letto per questa pagina.
- F0175: Peter Singer, "All Animals Are Equal", Philosophic Exchange, 1974. Letto in una ristampa
  per le due frasi citate in questa pagina; citato anche in F0167 sez. 1.1.
- F0003: Jeff McMahan (registrato nel dominio aborto); l'esempio dei "Superchimps" come riportato
  in F0168 sez. 5.4.
