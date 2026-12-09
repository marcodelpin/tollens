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
(razionalità, autocoscienza, capacità di soffrire), e alcuni esseri umani hanno P in grado non
superiore a quello di alcuni animali (i "casi marginali": nelle parole della Stanford Encyclopedia,
F0167 sez. 1.3.1, "infants, children, people in comas"), allora o quegli esseri umani non hanno lo
status o quegli animali lo hanno. L'argomento è scritto qui come insieme di premesse, poi ogni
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
| A0136 | L'argomento dei casi marginali: coerenza ("stesso grado di P, stesso status") e un essere umano con P nello stesso grado di un animale (`amc_dilemma`); un criterio "status esattamente quando P raggiunge t" (`amc_threshold_gives_consistency`) | VALIDO: o l'essere umano non ha lo status o l'animale lo ha (`amc_dilemma`); VALIDO: un criterio a soglia sulla sola P dà la premessa di coerenza (`amc_threshold_gives_consistency`); senza coerenza la conclusione fallisce in un modello con due esseri (`amc_without_consistency_model`) | la coerenza; le risposte A0137, A0139 e A0140 la respingono ciascuna per la sola P, e A0141 è la replica di Singer a esse | F0169, F0170, F0171; F0167 sez. 1.3.1 |
| A0137 | Concezione per specie (norma della specie): status se il grado di P dell'essere OPPURE la norma della sua specie raggiunge t (`kind_view_splits_equal_degree`, `kind_view_rejects_consistency`, `kind_view_protects_every_human`, `kind_view_model`) | VALIDO: un essere umano e un animale con lo stesso grado sotto t differiscono nello status quando solo la norma della specie umana raggiunge t (`kind_view_splits_equal_degree`); VALIDO: la concezione respinge la premessa di coerenza di A0136 (`kind_view_rejects_consistency`); VALIDO: ogni membro della specie umana ha lo status, tramite il criterio della capacità radicale M5 del dominio aborto, importato (`kind_view_protects_every_human`); CONSISTENTE: un modello delle sue premesse (`kind_view_model`) | la regola della specie (premessa di Cohen): conta la norma della specie, non solo il grado individuale | Cohen 1986, F0172, e forse Scanlon 1998, F0174, come riportati in F0168 sez. 5.4 |
| A0138 | Obiezione di arbitrarietà alla concezione per specie: lo stesso individuo, con la propria P invariata, prima e dopo che cambia la norma della sua specie (i "Superchimps" di McMahan, come riportati in F0168 sez. 5.4) (`kind_view_status_moves_with_norm`, `kind_view_vs_own_properties`) | VALIDO: con la regola della specie l'essere acquista lo status quando cambia solo la sua specie (`kind_view_status_moves_with_norm`); INCONSISTENTE: la regola della specie, quel caso, e "lo status non cambia quando nulla cambia nell'essere" (`kind_view_vs_own_properties`) | la premessa che lo status dipende dall'essere stesso; chi difende A0137 la respinge | F0168 sez. 5.4 (Feinberg 1980, Sumner 1981, McMahan 2002, F0003, come riportati lì) |
| A0139 | Concezione relazionale: status se il grado di P raggiunge t OPPURE l'essere sta in una relazione (essere figlio di qualcuno) (`relational_view_splits_equal_degree`, `relational_view_rejects_consistency`) | VALIDO: un essere umano e un animale con lo stesso grado sotto t differiscono nello status quando solo l'essere umano sta nella relazione (`relational_view_splits_equal_degree`); VALIDO: la concezione respinge la premessa di coerenza di A0136 (`relational_view_rejects_consistency`) | la regola relazionale (premessa di Kittay): una relazione, non la sola P, fonda lo status | Kittay 2005, F0173, come riportata in F0168 sez. 5.5; Nozick 1997 e forse Scanlon 1998, F0174, come riportati lì |
| A0140 | Risposta della potenzialità: status se il grado di P OPPURE il grado che l'essere può sviluppare senza perdere la propria identità raggiunge t (`potentiality_covers_infant`); la sua obiezione, un essere umano con una menomazione grave e permanente (`potentiality_vs_every_human`) | VALIDO: un neonato sotto t con quella potenzialità ha lo status, un animale con lo stesso grado senza di essa no (`potentiality_covers_infant`); INCONSISTENTE: la regola della potenzialità, una menomazione permanente sotto t, e "ogni essere umano ha lo status" (`potentiality_vs_every_human`) | la regola della potenzialità; contro di essa, la permanenza della menomazione (F0168 sez. 5.2: queste concezioni sono "underinclusive") | F0168 sez. 5.2 |
| A0141 | Replica di Singer alle concezioni per specie e relazionale: lo status segue le capacità proprie dell'essere, quindi l'appartenenza alla specie o una relazione non è una differenza moralmente rilevante (`singer_reply_vs_split_verdicts`) | INCONSISTENTE: la premessa di Singer, lo stesso grado, l'essere umano con lo status e l'animale senza (`singer_reply_vs_split_verdicts`) | la premessa di Singer, che riformula la premessa di coerenza di A0136; i verdetti divisi di A0137 e A0139 la respingono | Singer 1974, F0175, come citato in F0167 sez. 1.1 ("The pattern is the same in each case"); Singer 1993, F0170, come riportato in F0168 |
| A0142 | Tra domini: lo stesso criterio a soglia su P, usato nel dominio aborto per negare lo status all'embrione precoce, applicato agli animali e al neonato (`same_threshold_both_domains`, `same_threshold_newborn`, con M1 del dominio aborto importato) | VALIDO: per P = senzienza, il criterio che nega lo status all'embrione lo concede a ogni animale il cui grado raggiunge t (`same_threshold_both_domains`); INCONSISTENTE: il criterio, un neonato sotto t, e "il neonato ha lo status" (`same_threshold_newborn`) | il criterio a soglia stesso: una posizione che lo mantiene per l'embrione lo mantiene anche per l'animale e per il neonato | F0167 sez. 1.4; F0168 sez. 5.1; dominio aborto, `Proofs/Abortion/Phase2Criteria.lean` (M1, M3) |

Come le righe stanno insieme. A0136 mostra che l'argomento ha bisogno esattamente di una premessa
contestata, la coerenza sulla sola P, e che un criterio "status esattamente quando P raggiunge t" la
fornisce. Le risposte A0137, A0139 e A0140 mantengono il verdetto sull'essere umano aggiungendo una
seconda via allo status (la norma della specie, una relazione, la potenzialità), e ciascuna dimostra
che allora la coerenza sulla sola P cade; A0138 e la seconda metà di A0140 sono obiezioni a due di
quelle vie, ciascuna con la premessa che la regge; A0141 è la replica di Singer, che riformula la
coerenza come premessa sulle capacità proprie dell'essere ed è quindi INCONSISTENTE con i verdetti
divisi. Quale premessa mantenere non è deciso qui.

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
- F0175: Peter Singer, 1974, come citato in F0167 sez. 1.1; non letto per questa pagina.
- F0003: Jeff McMahan (registrato nel dominio aborto); l'esempio dei "Superchimps" come riportato
  in F0168 sez. 5.4.
