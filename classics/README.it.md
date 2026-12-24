[English](README.md) | **Italiano**

# Argomenti classici - calibrazione su verdetti pubblicati

Stato dell'analisi: profondità 1: 59 righe (criteri soddisfatti singolarmente, su 59 righe: fonte per ogni premessa 0, obiezioni e repliche 27, taratura su un risultato pubblicato 24); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Il dibattito sull'aborto, ora nel repository [tollens-debates](https://github.com/marcodelpin/tollens-debates), è un caso di studio. Questo dominio formalizza
argomenti celebri e consolidati da tempo, il cui verdetto FORMALE è già stato pubblicato, e controlla che
Lean lo riproduca: l'accordo è un indizio che il metodo (embedding, vocabolario dei verdetti, snippet più
controllo negativo) è solido; un disaccordo indicherebbe un difetto nel metodo o nella fonte. Come
ovunque in questo repository, un verdetto dice che cosa SEGUE da quali premesse, mai se una premessa o una
conclusione sia vera.

A0033-A0035 (la Prima via e la Tertia via di Tommaso d'Aquino, le obiezioni di Hume) sono diversi: non è stata
trovata alcuna formalizzazione verificata a macchina della Prima o della Terza via, quindi sono lavoro
formale NUOVO, non calibrazione; lì la colonna "verdetto pubblicato" riporta il verdetto INFORMALE della
letteratura (si veda la ricerca sotto la tabella).

A0036-A0040 sono misti. A0036 è calibrazione: la massima della promessa menzognera ha un verdetto pubblicato
verificato a macchina (Singh 2022, Isabelle/HOL), e Lean arriva allo stesso verdetto da una codifica indipendente
che lascia cadere una delle condizioni di Singh (nota di codifica più sotto): l'accordo è sull'esito, non sulla
derivazione; per
A0037 e A0038 l'articolo di Singh tratta gli stessi casi, e il confronto è riportato riga per riga. Per A0039 e
A0040 (Descartes, Meditazione V; l'obiezione di Kant) la ricerca del 2026-12-07 non ha trovato alcuna
formalizzazione verificata a macchina; i file Lean 4 pubblicati dal 15 dicembre 2026 sono confrontati nelle
note. Il "verdetto pubblicato" è quello informale della Stanford Encyclopedia of Philosophy.

A0041-A0042 (Spinoza, Etica I; l'obiezione di Leibniz a P5) si possono confrontare con lavori verificati a
macchina e automatici: una verifica in Coq della formalizzazione di Jarrett del 1978 (P1-P11), uno studio
con Prover9 di P11 (Horner 2019) e due formalizzazioni in Lean 4 della Parte I (2026). Concordano con la
nostra dove si sovrappongono: P11 richiede una premessa secondo cui un Dio è possibile o concepibile, P5
richiede più di quanto Spinoza enunci (si vedano le note sotto la tabella).

A0043-A0046 (il migliore dei mondi possibili di Leibniz; il problema logico del male di Mackie; la difesa del
libero arbitrio di Plantinga; l'obiezione di Voltaire e di Hume a Leibniz) sono lavoro formale nuovo: non
è stata trovata alcuna formalizzazione verificata a macchina di nessuno di essi, solo sistemi formali
carta e penna (si vedano le note). La colonna "verdetto pubblicato" riporta i verdetti informali della
letteratura; nel caso di Mackie e Plantinga quel verdetto riguarda a sua volta la coerenza, e Mackie
concesse nel 1982 che il problema del male non mostra che le dottrine centrali del teismo siano
logicamente inconsistenti (come citato dalla Internet Encyclopedia of Philosophy).

A0047-A0052 (l'argomento del disegno di Paley letto come deduzione e come inferenza alla migliore
spiegazione, con la selezione naturale di Darwin come rivale; le obiezioni di Hume; la scommessa di
Pascal, l'obiezione dei molti dèi e le strategie miste di Hajek) sono lavoro formale nuovo: non è stata
trovata alcuna formalizzazione verificata a macchina di nessuno dei due argomenti (si vedano le note). Per
A0047-A0051 la colonna "verdetto pubblicato" riporta i verdetti informali della letteratura. A0052 è più vicino
alla calibrazione: Hajek (2003) ha pubblicato un verdetto sulla forma della scommessa, "invalid" una volta
che le strategie miste contano come atti, e Lean ne riproduce il passo chiave nell'aritmetica estesa che
usano Hajek e la SEP.

A0053-A0056 (il cogito di Descartes letto come inferenza; l'"es denkt" di Lichtenberg; il primo paralogismo
di Kant; la lettura performativa di Hintikka) sono misti. A0053 è vicino alla calibrazione: Hintikka (1962)
ha pubblicato il verdetto che "B(a) -> (Ex)(x = a)" è dimostrabile solo perché la logica usuale presuppone
che ogni termine singolare denoti, e che senza quel presupposto "this we cannot do"; Lean riproduce
entrambe le metà. A0054-A0056 sono stati scritti indipendentemente da ogni altra
formalizzazione. La ricerca del 2026-12-07 non ne aveva trovata alcuna; una del passo dal pensiero a chi
pensa esisteva già (formal-logos, dal 27 ottobre 2026) e dà gli stessi verdetti di A0054 (si vedano le note); la
colonna "verdetto pubblicato" riporta i verdetti informali dei testi e della letteratura.

A0057-A0061 (Hegel: l'obiezione del formalismo vuoto alla legge morale di Kant, la contraddizione; Nietzsche:
l'eterno ritorno e il controesempio di Simmel, la genealogia e la fallacia genetica, il prospettivismo e
l'autoconfutazione) richiedono prima un'avvertenza. La maggior parte di Hegel e di Nietzsche non è scritta
come argomenti premesse-conclusione. Sono formalizzate solo le tesi che la letteratura secondaria stessa
ricostruisce come argomenti, nella forma che quella letteratura dà loro (la ricostruzione è indicata in
ogni riga); si tratta di una scelta interpretativa, ed esistono altre letture, alcune delle quali negano
che il testo argomenti affatto (sono indicate nelle note). A0058 riproduce un controesempio pubblicato (LP,
SEP "Paraconsistent Logic"); A0059 concorda con una formalizzazione verificata a macchina in Lean 4 e
Mathlib degli stessi due verdetti, trovata nella ricerca; A0057, A0060 e A0061 sono lavoro formale nuovo.

A0062-A0065 (fondamenti: la Legge fondamentale V di Frege e il paradosso di Russell, la lettura tipata e
l'emendamento V' di Frege stesso; Hilbert e Brouwer sul terzo escluso) sono per lo più calibrazione.
L'inconsistenza della Legge fondamentale V è da manuale, e il suo nucleo, "nessuna mappa iniettiva dagli
insiemi su un tipo al tipo", è un teorema di Mathlib di Lean (`Function.cantor_injective`); il paradosso
di Russell per gli insiemi è `ru` in set.mm di Metamath. Che V' non abbia alcun modello con due oggetti è
stato pubblicato da Quine (1955) e Cook (2019) (SEP "Russell's Paradox", supplemento); A0063 lo riproduce
per due oggetti e per ogni dominio con una mappa iniettiva che sposta ogni oggetto, non per ogni dominio
con due o più oggetti. Un controesempio di Kripke al terzo escluso è verificato a macchina in Lean 3
(Bentzen, Chen e Guo); A0065 lo riproduce e lo estende all'eliminazione della doppia negazione. I verdetti
dicono che cosa deriva ciascun insieme di regole; non dicono quale logica accettare.

A0066-A0069 (prescienza divina e libero arbitrio: il De libero arbitrio di Erasmo, 1524, e il De servo
arbitrio di Lutero, 1525, con Boezio e Ockham; l'Eutifrone di Platone e la terza via di Adams e Alston)
sono calibrazione. Un file Lean 4 (REL_05 del repository "philosophy" di SituationistAI) dimostra che
l'argomento fatalista è valido sotto una premessa che tiene fissa la conoscenza di Dio tra le
alternative dell'agente, e che questa premessa è falsa quando l'agente può prendere l'una o l'altra di
due opzioni; A0066 e A0067 raggiungono entrambi i verdetti da una codifica indipendente. Moduli Lean 4 di
"formal-logos" di M. Brantner dimostrano che la copertura del dilemma richiede premesse aggiuntive e che
una bontà identica alla natura di Dio non dà nessuno dei due corni; A0068 e A0069 concordano. Lavoro formale
nuovo: la fallacia di ambito ("necessità della conseguenza" non dà "necessità del conseguente", Core) e
l'argomento di Socrate stesso in Eutifrone 10a-11b. Associare Erasmo e Lutero a delle premesse è
un'interpretazione, citata dai loro testi. I verdetti dicono che cosa segue da quali premesse; non dicono
chi abbia ragione.

A0070-A0073 (l'argomento della contingenza nel dibattito della BBC del 1948, Copleston contro Russell; la
corrispondenza Leibniz-Clarke del 1715-1716 sullo spazio assoluto, e le due sfere di Black del 1952) sono
calibrazione dove è stata trovata una controparte verificata a macchina e lavoro formale nuovo altrove.
Moduli Lean 4 di "formal-logos" di M. Brantner dimostrano che la copertura degli enti contingenti da parte
di un tutto con una causa attuale esterna alle sue parti dà una causa necessaria (A0070 concorda), che non
esiste alcun selettore di posizioni assolute covariante per traslazione in un profilo unidimensionale
mentre la ragione volitiva di Clarke non è confutata (A0072 concorda, con il principio di ragion
sufficiente contrastivo al posto della covarianza), e danno un modello "alla Black" in cui l'identità
degli indiscernibili fallisce (A0073 concorda). Lavoro formale nuovo: le repliche di Russell (A0071), la forma
PII dell'argomento della traslazione e il modello di Clarke. L'identità degli indiscernibili è un concetto
Core (`Proofs/Core/Indiscernibles.lean`). I verdetti dicono che cosa segue da quali premesse; non dicono
chi abbia ragione.

A0074-A0078 (il problema del carrello, Foot 1967 contro Thomson 1976, 1985 e 2008; la stanza cinese di Searle
del 1980 con le repliche del sistema, della mente virtuale e del robot; il gioco dell'imitazione di Turing
del 1950 letto come criterio sufficiente, contro la stanza) sono calibrazione dove sono state trovate
controparti verificate a macchina: moduli Lean 4 di formal-logos derivano i verdetti comuni sul carrello
dal doppio effetto, escludono il consequenzialismo dell'atto mediante il verdetto della passerella e la
deontologia del non uccidere mediante il verdetto dello scambio, e separano il doppio effetto dalla
deviazione sul circuito ad anello (A0074-A0075 concordano); ZTL dimostra che i principi del contare e del fare
sono una coppia inconsistente sullo scambio (A0075 concorda); un calcolo degli eventi deontico automatico
(Govindarajulu e Bringsjord 2017, non Lean) permette lo scambio e vieta la spinta (A0074 concorda); il
modulo sulla stanza cinese di formal-logos confuta il funzionalismo del programma mediante la stanza, con
l'uomo come portatore o con interiorizzazione ed ereditarietà, e modella la replica del sistema con
l'ereditarietà falsa (A0076-A0077 concordano). Lavoro formale nuovo: il sillogismo di Searle del 1984, la sua
risposta alla replica del robot e il modello della replica del robot, gli insiemi di premesse di Thomson
del 1985 e del 2008, e tutto A0078. Turing e Searle non hanno mai dibattuto (Turing morì nel 1954); A0078
accoppia il criterio di Turing con l'argomento scritto contro di esso. "Condizione sufficiente" è un
concetto Core (`Proofs/Core/Sufficiency.lean`). I verdetti dicono che cosa segue da quali premesse; non
dicono chi abbia ragione, né se una qualche macchina o un modello linguistico pensi.

A0079-A0086 (Wittgenstein) hanno un'avvertenza propria: Wittgenstein scrive raramente argomenti
premesse-conclusione, e l'opera tarda dice di non avanzare tesi. Sono formalizzate solo ricostruzioni che
la letteratura secondaria stessa fornisce, ciascuna è citata, e ciascuna è una scelta interpretativa.
A0079-A0080: il Tractatus, secondo il suo stesso criterio di senso (4.003, 4.06, 4.12, 6.53, 6.54), è
autoconfutante se le sue proposizioni sono rivendicate come verità (la Prefazione chiama la loro verità
"unassailable and definitive"), consistente nella lettura risoluta di Diamond e Conant, dove esse sono
delucidazioni riconosciute come nonsenso, e nella lettura tradizionale purché ciò che esse "mostrano" non
sia detto vero nel senso del libro stesso; lo schema dell'autoapplicazione è quello del prospettivismo di
Nietzsche (A0061) ed è ora un concetto Core (`Proofs/Core/SelfApplication.lean`). A0081-A0082: le lezioni del
1939 (appunti degli studenti, a cura di Diamond 1976; Turing vi assisteva), ricostruite da Berg Matthiasson
(2020) e Vanrie (2024): l'esplosione classica e la derivazione di C. I. Lewis sono VALID, e un calcolo
esplosivo con una contraddizione nascosta deriva una falsità sul ponte; nella LP di Priest, ora in
`Proofs/Core/Paraconsistent.lean` e condivisa con Hegel (A0058), una contraddizione vale senza conseguenze
banali e il sillogismo disgiuntivo, il passo di cui la derivazione di Lewis ha bisogno, fallisce.
A0083-A0084: il plus e quus di Kripke (1982): ogni registro finito dell'uso passato che si adatta a una
funzione si adatta a due funzioni che differiscono al di là di esso (VALID, dimostrato per ogni registro
che si adatta a qualche funzione; un registro che dà due risposte alla stessa domanda non si adatta a
nessuna), e la conclusione scettica "nessun fatto fissa che cosa intendo" richiede la premessa che il
significato si riduca a quel registro; un fatto di significato primitivo e una disposizione totale danno
ciascuno un modello consistente senza di essa. Se l'argomento sia di Wittgenstein è controverso. A0085-A0086:
l'argomento del linguaggio privato nella lettura che la SEP chiama Ortodossa (una regola richiede un
controllo indipendente dall'impressione di seguirla; un diario privato non ne ha alcuno) è VALID, come lo
è la sua forma di PI 202; la replica cartesiana (accesso infallibile in prima persona, come nel cogito,
A0053) respinge la prima premessa e ha un modello. Sono stati trovati lavori precedenti verificati a
macchina, confrontati nelle note: formal-logos (Lean 4) ha il regresso dell'interpretazione di PI 198-201,
un profilo del criterio di correttezza suggerito da PI 258 e 265, e uno schema di autoapplicazione con
un'istanza verificazionista; una formalizzazione in Lean 4 del Tractatus classifica 6.53-6.54 come fuori
dal suo ambito. Nessuna divergenza; le otto righe sono lavoro formale nuovo.

Ricontrollo: `bash verify.sh` (prima tabella, "Classic arguments"). Teoremi:
`Proofs/Classics/GoedelOntological.lean`, `Proofs/Classics/Condorcet.lean`,
`Proofs/Classics/Anselm.lean`, `Proofs/Classics/Aquinas.lean`, `Proofs/Classics/Kant.lean`,
`Proofs/Classics/Descartes.lean`, `Proofs/Classics/Spinoza.lean`, `Proofs/Classics/Evil.lean`,
`Proofs/Classics/Paley.lean`, `Proofs/Classics/Pascal.lean`, `Proofs/Classics/Cogito.lean`,
`Proofs/Classics/Hegel.lean`, `Proofs/Classics/Nietzsche.lean`,
`Proofs/Classics/Frege.lean`, `Proofs/Classics/Intuitionism.lean`,
`Proofs/Classics/Foreknowledge.lean`, `Proofs/Classics/Euthyphro.lean`,
`Proofs/Classics/Contingency.lean`, `Proofs/Classics/LeibnizClarke.lean`,
`Proofs/Classics/Trolley.lean`, `Proofs/Classics/ChineseRoom.lean`, `Proofs/Classics/Turing.lean`,
`Proofs/Classics/Wittgenstein.lean`.

Che cosa esiste già per A0028 e A0029: C. Benzmueller ha pubblicato un port in Lean 4 del dataset Isabelle/HOL di
Benzmueller e Scott sull'argomento di Goedel e sulla variante di Scott ("Goedel's and Scott's Variants of
the Ontological Argument in Lean 4 and TPTP THF", arXiv:2609.26806, v1 14 settembre 2026, v3 1 ottobre
2026, https://arxiv.org/abs/2609.26806); il suo abstract riporta, tra gli altri risultati, che l'esistenza
necessaria e il collasso modale di Scott richiedono solo un frame simmetrico (KB).
`GoedelOntological.lean` è una riproduzione INDIPENDENTE, scritta a partire dagli assiomi pubblicati in
ECAI 2014 e IJCAI 2016, non da quel port. A0028 e A0029 riproducono risultati pubblicati nel 2014 e nel
2016 e non aggiungono risultati nuovi sull'argomento; i loro controesempi sono dimostrati in Lean
(`G1_needs_symmetry`, `G3_needs_A5`). Lavori successivi vanno oltre: C. Benzmueller, arXiv:2609.36279
(2026, https://arxiv.org/abs/2609.36279), su che cosa stabiliscono le dimostrazioni fatte in questo
embedding; B. Lindheim, "A certified map of variants of Goedel's ontological argument" (19 ottobre 2026,
https://github.com/kodakodapa/autoresearch-findings), che percorre ogni sottoinsieme degli assiomi di
ciascuna variante su nove classi di frame, con dimostrazioni Lean e controesempi finiti; C. Muehlenbeck e
C. Benzmueller sul collasso modale nelle varianti (Logic and Logical Philosophy, 2026,
https://doi.org/10.12775/LLP.2026.007), citato qui dalla bibliografia di arXiv:2609.36279, non letto.

| id | argomento | nostro verdetto (Lean) | verdetto pubblicato | concorda | fonte |
|---|---|---|---|---|---|
| A0028 (era K1) | Argomento ontologico di Goedel, variante di Scott (A1-A5, D1-D3 con l'essenza di Scott) | G1 VALID nella logica KB: necessariamente, esiste un essere simile a Dio (`G1_necessary_existence`); non valido in K (`G1_needs_symmetry`, un controesempio a 2 mondi). G2 CONSISTENT: un modello (`G2_scott_model`). G4 VALID in KB: collasso modale, ogni proposizione vera è necessaria (`G4_modal_collapse`) | T3 dimostrato, "logic KB is sufficient", "for K a countermodel is reported"; "the axioms and definitions from Fig. 1 are consistent"; collasso modale implicato (Sobel 1987) | sì | Benzmueller e Woltzenlogel Paleo, ECAI 2014, Fig. 1 e Sez. 4 risultati 1, 3, 6, https://page.mi.fu-berlin.de/cbenzmueller/papers/C40.pdf (doi:10.3233/978-1-61499-419-0-93); IJCAI 2016 Sez. 2 per Sobel 1987; Sobel 2004, Logic and Theism, cap. IV sez. 6 |
| A0029 (era K2) | Argomento ontologico di Goedel, definizione originale di essenza di Goedel (senza il congiunto "phi(x)") | G3 INCONSISTENT già nella logica K: A1a, A2, A5 con l'essenza di Goedel implicano False (`G3_goedel_original_inconsistent`); senza A5 il resto ha un modello (`G3_needs_A5`) | inconsistente; verificato in HOML K tramite l'Empty Essence Lemma | sì | Benzmueller e Woltzenlogel Paleo, IJCAI 2016, Sez. 4, https://www.ijcai.org/Proceedings/16/Papers/137.pdf (prima rilevazione: ECAI 2014 risultato 5, "seems inconsistent") |
| A0030 (era K3) | Paradosso di Condorcet: tre votanti coerenti (A>B>C, B>C>A, C>A>B) | VALID: la maggioranza a coppie è ciclica, A batte B, B batte C, C batte A (`condorcet_cycle`, per `decide`); nessun vincitore di Condorcet | l'ordinamento a maggioranza può essere ciclico anche quando ogni votante presenta una graduatoria (stesso profilo) | sì | Condorcet 1785, Essai sur l'application de l'analyse a la probabilite des decisions rendues a la pluralite des voix, come presentato nella Stanford Encyclopedia of Philosophy, "Voting Methods", Sez. 3.1, https://plato.stanford.edu/entries/voting-methods/ |
| A0031 (era K4) | Argomento di Anselmo, Proslogion II, letto con una descrizione definita "ciò di cui non si può pensare nulla di maggiore" in una logica libera negativa (Oppenheimer-Zalta) | VALID con le premesse del 1991: logica delle descrizioni, Premessa 1, Premessa 2, connessione (`anselm_valid_OZ1991`). Versione semplificata (solo Premessa 2): VALID solo con "maggiore di" ATOMICO (`anselm_valid_simplified`); senza di esso un controesempio (`anselm_simplified_needs_G_atomic`); con esso la Premessa 2 è equivalente alla conclusione (`anselm_premise2_iff_conclusion`). Premesse di Rushby (P1, someone, reality_trumps, trichotomy): VALID (`anselm_valid_rushby`), P1 necessaria (`rushby_needs_P1`) | O&Z 1991: valido; O&Z 2011 (Prover9): valido dalla sola Premessa 2; Rushby 2013 (PVS): God_exists dimostrato; Blumson 2017 (Isabelle): versione del 1991 verificata, versione semplificata NON verificata (controesempio di Nitpick) finché "maggiore di" non è dichiarato atomico | sì con ciascuno, una volta allineati gli insiemi di premesse: O&Z 2011 e Blumson NON CONCORDANO sulla versione semplificata; la differenza è l'atomicità di "maggiore di", implicita nella resa al primo ordine di O&Z, esplicita in quella di Blumson e nella nostra | https://mally.stanford.edu/Papers/ontological.pdf ; https://mally.stanford.edu/Papers/ontological-computational.pdf (Sez. 3.4) ; https://www.csl.sri.com/users/rushby/papers/ontological.pdf (Sez. 3-4) ; https://www.isa-afp.org/entries/AnselmGod.html (Sez. 4-5, 7) |
| A0032 (era K5) | L'"isola perfetta" di Gaunilone: la stessa forma con "isola di cui non si può pensare nulla di maggiore" | forma VALID: l'isola segue dalle premesse parallele (`gaunilo_island_valid`, `gaunilo_island_simplified_valid`). La replica "la grandezza delle isole non ha massimo" (`NoMaximum`) rende falsa la Premessa 1 (`gaunilo_blocked_premise1`) e, con "maggiore" ed "esiste nella realtà" atomici, falsa la Premessa 2 (`gaunilo_blocked_premise2`); ogni premessa della replica è necessaria (`gaunilo_needs_no_maximum`, `gaunilo_premise2_needs_E_atomic`); la replica è consistente (`palm_trees_no_maximum`) | la parodia non mette in difetto la forma; è bloccata dalla Premessa 1 (Rushby 2013: "P1 is surely false for his interpretation"); replica di Plantinga: nessun massimo intrinseco per le isole (SEP, Ontological Arguments, Sez. 11) | sì | https://www.csl.sri.com/users/rushby/papers/ontological.pdf (Sez. 4) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sez. 11 Parodies) |
| A0033 (era K6) | Tommaso d'Aquino, Prima via (ST I q.2 a.3): tutto ciò che è mosso è mosso da altro; nessun regresso all'infinito dei motori; qualcosa è mosso; dunque un primo motore, non mosso da alcun altro | VALID con "nessun regresso all'infinito" enunciato come buona fondatezza di "muove" (`prima_via_valid`); con essa, "mosso da altro" non è necessario, segue (`prima_via_by_another_follows`); senza di essa un controesempio, una catena infinita in cui n+1 muove n (`prima_via_needs_no_regress`); unicità NON data: due primi motori in un modello (`prima_via_not_unique`) | nessun verdetto pubblicato verificato a macchina trovato (lavoro NUOVO); il testo rivendica la conclusione da queste premesse; una voce Isabelle/HOL sulla Seconda via (AFP 2026) separa l'aciclicità dalla buona fondatezza e dà controesempi per eliminazione di premesse per argomenti di regresso della stessa forma | n/d | https://www.corpusthomisticum.org/sth1002.html ; https://www.newadvent.org/summa/1002.htm ; https://www.isa-afp.org/entries/Thomistic_Causal_Arguments.html |
| A0034 (era K7) | Tommaso d'Aquino, Tertia via (ST I q.2 a.3): ciò che può non essere in qualche tempo non è; dunque, se tutto può non essere, in qualche tempo nulla era; allora nulla sarebbe ora; dunque qualcosa di necessario; nessun regresso all'infinito di necessari causati; dunque qualcosa di necessario per sé | il passo "ogni cosa in qualche tempo non è" -> "in qualche tempo nulla è" INVALID (scambio di quantificatori; controesempio, due cose e due tempi, `tertia_step_invalid`); VALID con tre premesse esplicite, un numero finito di cose, ciascuna con un inizio, un passato in cui due momenti qualsiasi hanno un momento comune anteriore (`tertia_step_valid`), le prime due ciascuna decisiva (`tertia_step_needs_finitely_many`, `tertia_step_needs_began`); l'intero argomento VALID con queste più "nulla comincia dal nulla", "qualcosa esiste ora", "le cause della necessità sono necessarie" e nessun regresso (`tertia_via_valid`), la premessa sul regresso decisiva (`tertia_second_half_needs_no_regress`) | il passo è fallace nella lettura "ciascuno non esiste in qualche tempo/mondo" (Rowe 1975, Plantinga 1967, Kenny 1969, come riportato dalla SEP); Haldane: fallace solo in una lettura temporale | sì (verdetto informale); lavoro formale NUOVO | https://plato.stanford.edu/entries/cosmological-argument/ (Sez. 5.2) ; https://www.corpusthomisticum.org/sth1002.html |
| A0035 (era K8) | Hume, Dialoghi sulla religione naturale, Parte IX (Cleante): (a) una successione eterna non ha bisogno di una causa generale; (b) la causa del tutto è spiegata dalle cause delle parti; (c) perché l'universo materiale non potrebbe essere l'essere necessariamente esistente | (a) CONSISTENT: una catena infinita, ogni membro causato da un altro, nessun primo membro, non ben fondata (`hume_infinite_chain_consistent`): colpisce `no_regress` di A0033 e A0034. (b) INVALID: "ogni parte ha una causa" non dà "il tutto ha una causa" (`hume_composition_invalid`): colpisce il sostegno alla premessa sul regresso, non la validità di A0033/A0034. (c) CONSISTENT: un modello di ogni premessa di `tertia_via_valid` il cui unico essere necessario è letto come il mondo materiale (`hume_material_world_consistent`): colpisce l'identificazione finale "e questo tutti chiamano Dio", che richiede un'ulteriore premessa | Le tesi di Hume stesso; SEP Sez. 5.2 (Russell, Rundle: l'universo o la materia-energia come essere necessario) e Sez. 5.3 (le venti particelle di Hume; la replica di Rowe, il principio Hume-Edwards) | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/4583 (Parte IX) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sez. 5.2, 5.3) |
| A0036 (era K9) | Kant, Fondazione 4:421-422: Formula della legge universale, lettura della contraddizione pratica (una massima è vietata se, universalizzata, vanifica il proprio scopo); la massima della promessa menzognera | VALID: con la Formula della legge universale come premessa su "vietato", "la fiducia crolla" (dove chiunque sia nel bisogno promette falsamente, nessuna promessa del genere è creduta) e "il prestito richiede di essere creduti", la massima è vietata (`lying_promise_prohibited`); ogni premessa decisiva (`lying_promise_needs_ful`, `lying_promise_needs_trust_collapse`, `lying_promise_needs_loan_needs_belief`); le premesse sono consistenti e il test separa la promessa menzognera da quella onesta (`ful_model_lying_vs_honest`) | Singh 2022 (Isabelle/HOL, logica deontica diadica, lettura della contraddizione pratica di Korsgaard): mentire è vietato, dall'assunzione della "convention of trust" e da uno scopo che richiede di essere creduti (Sez. 4.2, Fig. 1). Kant: la massima "could never hold as a universal law of nature". Lindner e Bentzen 2018 giungono a "impermissible" per la falsa promessa sotto la SECONDA formulazione (Formula dell'umanità), in modelli di agentività causale verificati da un model checker in Python | solo sull'esito (Singh): stesso verdetto, ma Lean assume "autodistruttiva, dunque vietata" per ogni massima senza la condizione di buona formazione di Singh (Definizione 5), che protegge proprio quella direzione e senza la quale il sistema di Singh è inconsistente; stesso verdetto, formula diversa (Lindner-Bentzen) | https://arxiv.org/abs/2207.10152 (Sez. 4.1-4.2) ; https://arxiv.org/abs/1801.03160 (Sez. 5.3) ; https://www.gutenberg.org/ebooks/5682 (4:421-422) |
| A0037 (era K10) | Constant (1797) contro Kant: l'assassino alla porta chiede dove sia il nostro amico; "non mentire mai" come dovere perfetto e "proteggi l'innocente" come dovere | INCONSISTENT: "non mentire mai", "proteggi" e la premessa del caso "la verità tradisce" (ogni risposta che non sia una menzogna lascia l'amico in pericolo) implicano False (`murderer_case_inconsistent`); ogni premessa decisiva, tre modelli CONSISTENT: Kant 1797 mantiene "non mentire mai" e rinuncia a "proteggi" (`kant_1797_model`), Constant restringe il dovere di verità a chi vi ha diritto e mente (`constant_model`), Kant 8:427 mette in dubbio la premessa del caso, l'amico potrebbe essere uscito (`kant_uncertainty_model`) | Constant: il dovere di verità vincola solo verso chi ha diritto alla verità; Kant 1797: la veridicità nelle dichiarazioni inevitabili è un dovere formale verso chiunque, qualunque sia il danno. Singh 2022 (Sez. 4.2, Fig. 3), seguendo Korsgaard: mentire all'assassino, descritto come mentire a un mentitore, è PERMESSO sotto la Formula della legge universale | sì per l'inconsistenza e il compromesso, con ciascuna fonte sulle sue premesse; per Singh, solo sull'esito: Singh deriva che la menzogna è PERMESSA dalla Formula della legge universale; Lean non deriva alcuna permissibilità (la sua formula è usata solo nella direzione "autodistruttiva, dunque vietata"): `constant_model` mostra soltanto che una menzogna è compatibile con "proteggere" una volta lasciato cadere "non mentire mai" per questo caso | https://korpora.org/kant/aa08/425.html (8:425-427) ; https://arxiv.org/abs/2207.10152 (Sez. 4.2) |
| A0038 (era K11) | Il problema della descrizione della massima: il verdetto del test di universalizzazione dipende da come è descritta la massima | CONSISTENT, mostrato da un modello (`maxim_description_changes_verdict`): vale la Formula della legge universale, le due premesse della riga della promessa menzognera valgono per la massima ampia, e la falsa promessa di John Doe ricade sotto "quando sono nel bisogno, prometto falsamente" e sotto "quando sono nel bisogno e mi chiamo John Doe, prometto falsamente"; la prima è autodistruttiva, la seconda no; il test è soddisfatto dalla descrizione ristretta | Singh 2022, Sez. 4.1, nota 3 ("tailoring objection", che cita Kitcher 2003 e Wood 1999): "When my name is John Doe, I will lie to get some easy money" supera il test; dichiarato come limite | sì, solo informale: la nota di Singh dà la massima di John Doe in prosa, come esempio di un limite della formalizzazione, e non enuncia alcun risultato formale per questo caso | https://arxiv.org/abs/2207.10152 (Sez. 4.1, nota 3) |
| A0039 (era K12) | Descartes, Meditazione V: l'esistenza non può essere separata dall'essenza di un essere sommamente perfetto; dunque esso esiste | VALID con l'esistenza come predicato di oggetti del pensiero (che non devono necessariamente esistere): "idea" (un essere sommamente perfetto tra gli oggetti del pensiero) e "l'esistenza necessaria è una perfezione" danno un essere sommamente perfetto necessariamente esistente (`descartes_valid`); ogni premessa decisiva (`descartes_needs_idea`, `descartes_needs_ne_perfection`); premesse consistenti (`descartes_premises_consistent`) | "God has every perfection; independent existence is a perfection; (so) God exists": "the argument is valid" (SEP, Sez. 5); la premessa è negata da chi nega che Dio esista, a meno che enti non esistenti possano avere proprietà (Meinong) | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/23306 (Meditatio V) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sez. 5) |
| A0040 (era K13) | Kant, Critica della ragion pura A592-602/B620-630: "being is evidently not a real predicate" | con l'esistenza come quantificatore (le cose di un mondo = le cose che vi esistono, nessun predicato di esistenza), la premessa definitoria "il concetto contiene l'esistenza necessaria" dà solo il condizionale "se un essere sommamente perfetto esiste, esiste necessariamente" (`kant_conditional`, VALID); la conclusione incondizionata INVALID (`kant_unconditional_invalid`, un mondo, una cosa, nulla sotto il concetto); la premessa decisiva di A0039 qui riformulata È la conclusione (`kant_idea_is_the_conclusion`); un predicato di esistenza non aggiunge nulla a un concetto (`existence_adds_nothing`) | "By definition, God has every perfection; independent existence is a perfection; (so) God exists": "clearly invalid", il massimo che segue è "(by definition) God has independent existence" (SEP, Sez. 5); Kant: "if the existence of a Deity is posited", i suoi predicati non possono essere negati | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/4280 (A592-602/B620-630) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sez. 5) |
| A0041 (era K14) | Spinoza, Etica I: P7 "existence belongs to the nature of substances", P11 (prima dimostrazione) "God ... necessarily exists", P14 "besides God no substance can be granted or conceived" | VALID da premesse esplicite, con tre premesse che non figurano tra le Definizioni 1-8 e gli Assiomi 1-7: P7 (`spinoza_p7`) da Def. 3, Ass. 4, Def. 1 e `psr` "ogni cosa ha una causa, in sé o in altro" (enunciato da Spinoza solo più avanti, 1P8 secondo scolio, punto 3; P11 seconda dimostrazione); P11 (`spinoza_p11`) dalle premesse di P7 e `god_conceivable` "c'è un Dio tra le cose concepite" (Ass. 7, citato da Spinoza, riportato come non usato da Lean: segue dalla lettura di Def. 1, `axiom7_follows`); P14 (`spinoza_p14`) da P5 e `has_attribute` "ogni sostanza ha un attributo", senza P7 (solo che un Dio è concepito, non che esista necessariamente). P5 (`spinoza_p5`) richiede `by_attributes` (messi da parte i modi, le sostanze si distinguono per gli attributi) e `whole_essence` (condividere un attributo è condividerli tutti). Controesempi: `p7_needs_psr`, `p11_needs_god_conceivable`, `p14_needs_has_attribute`, `p14_needs_by_attributes`; premesse consistenti (`spinoza_premises_consistent`) | Jarrett 1978, verificato in Coq (2015): P11 dimostrata come "necessariamente un Dio esiste" con premesse soppresse, tra cui "possibilmente un Dio esiste"; Horner 2019 (Prover9): "Dio esiste" non può essere derivato dalle definizioni e dagli assiomi della Parte I, richiede assunzioni ausiliarie; Leibniz 1678: la dimostrazione "supposes ... that God is a possible substance" | sì (P11 richiede una premessa di esistenza o di possibilità); lavoro formale NUOVO per P7 e P14 | https://www.gutenberg.org/ebooks/3800 (Parte I) ; https://github.com/skbaek/Ethics (Coq, formalizzazione di Jarrett) ; https://doi.org/10.1515/opphil-2019-0012 (Horner, abstract) ; https://archive.org/details/11320592bsb (Leibniz, pp. 142-145) |
| A0042 (era K15) | Leibniz su Etica I P5: "two substances can be distinguished by their attributes and still have some attribute in common" (attributi c, d e d, e) | CONSISTENT: l'esempio di Leibniz è un modello (`leibniz_model`): due sostanze distinte per i loro attributi, ciascuna con un attributo, che condividono d; P5 fallisce. Variante: un Dio con ogni attributo e una sostanza con il solo d, P14 fallisce (`leibniz_p14_fails`). La premessa che blocca entrambi è `whole_essence`, "ogni attributo esprime l'intera essenza" (`whole_essence_blocks_leibniz`) | Bennett 1984 (come riportato da Nakamura 2026): la dimostrazione di P5 "cannot yield more than the conclusion that two substances could not have all their attributes in common"; Nakamura 2026 (Lean 4): un controesempio a quattro elementi a P5 sotto una ricostruzione basata sul PSR ("the Leibniz-Bennett objection") | sì; modello indipendente | https://archive.org/details/11320592bsb (Gerhardt I, pp. 142-143) ; https://arxiv.org/abs/2605.02331 ; https://plato.stanford.edu/entries/spinoza/ (Sez. 2.1) |
| A0043 (era K16) | Leibniz, Teodicea (1710) par. 7-10 e Monadologia par. 53-55: Dio, onnipotente, onnisciente e interamente buono, sceglie il migliore dei mondi possibili; il mondo attuale è quel mondo, mali compresi | VALID: da `god` (i tre attributi), `creates_best` (un tale essere crea ogni mondo migliore), `one_actual` (un solo mondo è attuale, quello che Dio crea) e `best_exists`, il mondo attuale è un mondo migliore (`leibniz_actual_is_best`) e contiene i suoi mali (`leibniz_evils_in_best`); `best_exists` decisiva: un controesempio senza massimo, n+1 migliore di n (`leibniz_needs_best_exists`); l'unicità del migliore segue dalle altre premesse (`leibniz_best_unique`); premesse consistenti (`leibniz_premises_consistent`). Con la premessa più forte di Leibniz `not_worse` ("Dio non crea un mondo quando ne è possibile uno migliore", Teodicea 8) l'esistenza di questo mondo dà un mondo migliore (`leibniz_world_proves_best`) e "nessun mondo migliore" è INCONSISTENT con la creazione (`leibniz_no_best_inconsistent`) | l'argomento "assumes there is a best possible world, rather than an infinite series of ever better worlds (see Adams 1972)"; Leibniz: "if there were not the best (optimum) among all possible worlds, God would not have produced any" (SEP, Leibniz on the Problem of Evil, Sez. 3.1) | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/17147 (Parte I, par. 7-10) ; https://archive.org/details/monadologyotherp00gott (par. 53-55) ; https://plato.stanford.edu/entries/leibniz-evil/ (Sez. 3.1) |
| A0044 (era K17) | Mackie, "Evil and Omnipotence" (1955): "God is omnipotent; God is wholly good; and yet evil exists", con "a good thing always eliminates evil as far as it can" e "there are no limits to what an omnipotent thing can do" | INCONSISTENT: la triade (Dio ha fatto il mondo attuale, che contiene il male), `eliminates`, `no_limits` e `evil_free_possible` (un mondo senza male è possibile, asserito da Mackie a p. 209) implicano False (`mackie_inconsistent`); ciascuna delle ultime tre decisiva, un modello ciascuna (`mackie_needs_no_limits`, `mackie_needs_eliminates`, `mackie_needs_evil_free_possible`) | Mackie: "From these it follows that a good omnipotent thing eliminates evil completely, and then the propositions that a good omnipotent thing exists, and that evil exists, are incompatible"; Plantinga (1974, p. 17): per mostrare che l'insieme è implicitamente contraddittorio le due premesse aggiuntive devono essere verità necessarie; egli sostiene che (19) non è vera così come è enunciata (pp. 18-22) | sì sulla derivazione; ciò che è contestato sono le premesse (A0045) | https://doi.org/10.1093/mind/LXIV.254.200 (pp. 200-201, 209-210) ; https://iep.utm.edu/evil-log/ (Sez. 2-4) |
| A0045 (era K18) | Plantinga, God, Freedom, and Evil (1974): la difesa del libero arbitrio; "(35) it was not within God's power to create a world containing moral good but no moral evil", "(36) God created a world containing moral good" | CONSISTENT: un modello con tre mondi (nessuna creatura; creature libere che talvolta sbagliano; creature libere che agiscono sempre bene, possibile ma tale da richiedere che Dio causi scelte libere), Dio onnipotente in senso ristretto, interamente buono (crea un mondo migliore tra quelli che Egli può creare), il male che esiste (`plantinga_model`). Falsifica `no_limits` di Mackie letto come "Dio può creare ogni mondo possibile" (`plantinga_falsifies_no_limits`) e `eliminates` di Mackie così come è enunciato (`plantinga_falsifies_eliminates`, il mondo senza creature non ha male); `eliminates` ristretto ai mondi con bene morale vale (`plantinga_keeps_eliminates_with_moral_good`). Restringere soltanto `no_limits` lascia l'insieme INCONSISTENT (`restricted_omnipotence_not_enough`) | Plantinga: (1) e (3) sono consistenti, come mostra un possibile stato di cose (pp. 24-26, 54-55); IEP: "As an attempt to rebut the logical problem of evil, it is strikingly successful"; Mackie 1982: la difesa mostra che le dottrine centrali del teismo non sono "logically inconsistent with one another" (come citato dalla IEP) | sì (verdetto informale); lavoro formale NUOVO | https://archive.org/details/godfreedomevil0000unse (pp. 16-30, 48-55) ; https://iep.utm.edu/evil-log/ (Sez. 4-6) |
| A0046 (era K19) | Voltaire, Poema sul disastro di Lisbona (1756) e Candide (1759); Hume, Dialoghi X-XI (le domande di Epicuro): tanto male, dunque questo non è il migliore dei mondi possibili | INVALID: "il mondo attuale contiene il male" non dà "è possibile un mondo migliore": controesempio, l'unico mondo senza quel male è peggiore, come Leibniz sostiene in Teodicea 10 (`voltaire_step_invalid`). VALID con `comparison` (un mondo possibile ha meno male e gli stessi altri beni) e `less_evil_better` (un tale mondo è migliore) (`voltaire_valid_with_comparison`), ciascuna decisiva (`voltaire_needs_comparison`, `voltaire_needs_less_evil_better`). `comparison` e `less_evil_better` insieme alle premesse di Leibniz di A0043 sono INCONSISTENT (`leibniz_voltaire_inconsistent`). L'argomento evidenziale (probabilistico) dal male (Rowe 1979) è fuori dal vocabolario dei verdetti e non è formalizzato | Leibniz nega il confronto: i mondi senza peccato e sofferenza "would be very inferior to ours in goodness" (Teodicea 10); Voltaire chiede "Think ye this universe had been the worse / Without this hellish gulf in Portugal?"; il Filone di Hume ammette che "pain or misery in man is compatible with infinite power and goodness in the Deity", "a mere possible compatibility is not sufficient" (Parte X); SEP: formulazioni di incompatibilità contro formulazioni evidenziali | sì (verdetto informale); lavoro formale NUOVO | https://archive.org/details/tolerationothere00volt (pp. 255-263) ; https://www.gutenberg.org/ebooks/19942 (cap. 1, 6) ; https://www.gutenberg.org/ebooks/4583 (Parti X-XI) ; https://plato.stanford.edu/entries/evil/ (Sez. 1.2, 3) |
| A0047 (era K20) | Paley, Natural Theology (1802) cap. 1-3: l'orologio "must have had a maker"; "contrivance must have had a contriver"; "every indication of contrivance ... which existed in the watch, exists in the works of nature", letto come deduzione | VALID: `design_principle` (tutto ciò che mostra adattamento delle parti a un fine ha un progettista) e `nature_adapted` danno "la natura ha un progettista" (`paley_deductive_valid`); entrambe decisive: l'orologio da solo non porta la conclusione alla natura, un controesempio con l'orologio progettato e l'occhio adattato no (`paley_needs_design_principle`), e `paley_needs_nature_adapted` | l'argomento di Paley "contains an informal statement" di uno schema deduttivo la cui seconda premessa è "any phenomenon exhibiting such Rs must be a product of intentional design"; le spiegazioni darwiniane fanno sì che quella premessa "look to simply be false" (SEP, Teleological Arguments, Sez. 2.2, 3) | sì (verdetto informale); lavoro formale NUOVO | https://archive.org/details/naturaltheologyo1802pale (cap. 1-3) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sez. 2.2, 3) |
| A0048 (era K21) | Paley letto come inferenza alla migliore spiegazione (SEP Schema 3), con la selezione naturale di Darwin (Origin of Species, 1859, cap. 4 e 6) come spiegazione rivale dell'adattamento | VALID con `design_beats_all` (il disegno spiega l'adattamento meglio di ogni altro candidato) (`paley_ibe_valid`); con la selezione naturale come candidato che lo spiega almeno altrettanto bene, INVALID: controesempio, la regola ed entrambe le premesse "spiega" valgono, il disegno non è accettato (`paley_ibe_darwin_countermodel`); con la regola letta come "solo se", un tale rivale blocca l'accettazione del disegno (`darwin_undercuts_ibe`, VALID); le premesse hanno un modello prima che sia elencato un rivale (`paley_ibe_premises_consistent`) | la selezione naturale "could account for the existence of many (perhaps all) of the Rs which we find in biology", quindi gli argomenti del disegno che poggiano su lacune biologiche "would be weakened--perhaps fatally"; ma "undercutting and explaining away are not necessarily the same thing" (SEP, Sez. 3); Darwin: "if it could be demonstrated that any complex organ existed, which could not possibly have been formed by numerous, successive, slight modifications, my theory would absolutely break down" (cap. 6) | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/1228 (cap. 4, 6) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sez. 2.3, 3) |
| A0049 (era K22) | Hume, Dialoghi sulla religione naturale, Parti IV-V (Filone): "why may not several deities combine"; "the first rude essay of some infant deity"; "a mental world ... requires a cause as much, as does a material world" | CONSISTENT: le premesse di A0047 con due progettisti distinti della natura (`hume_many_designers`) e con un progettista imperfetto (`hume_imperfect_designer`): unicità e perfezione richiedono ulteriori premesse. Con `mind_adapted` (la mente del progettista mostra adattamento, "una mente come quella umana") e `no_regress` (nessun regresso all'infinito dei progettisti, buona fondatezza del Core) le premesse sono INCONSISTENT (`hume_designer_regress_inconsistent`); senza `no_regress` una catena infinita di progettisti è un modello (`hume_designer_regress_model`) | Hume sostenne che "natural evils or apparently suboptimal designs might suggest e.g., an amateur designer or a committee of designers", che l'evidenza dà solo "finite (although perhaps enormous) power and wisdom", e che "the designing agent would itself demand explanation" (SEP, Sez. 2.1.1) | sì (verdetto informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/4583 (Parti IV-V) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sez. 2.1.1) |
| A0050 (era K23) | Pascal, Pensieri 233 (Brunschvicg) / 418 (Lafuma), "Infini rien": "there is here an infinity of an infinitely happy life to gain, a chance of gain against a finite number of chances of loss, and what you stake is finite" | VALID sotto la regola di decisione enunciata: con valori in un tipo con un massimo infinito (`XVal`), `salvation` (ricompensa infinita per chi scommette su un Dio esistente), `finite_rest`, `positive` (una qualsiasi probabilità positiva di Dio) e `meu_rule` (è richiesto l'atto di valore atteso strettamente massimo), scommettere su Dio è richiesto (`pascal_wager_valid`); il suo valore atteso è infinito qualunque siano le altre voci (`pascal_ev_for_infinite`); `positive` e `salvation` decisive, controesempi con probabilità 0 (`pascal_needs_positive_probability`) e con una ricompensa finita (`pascal_needs_infinite_reward`) | "A number of authors who have been otherwise critical of the Wager have explicitly conceded that the Wager is valid" (Mackie 1982, Rescher 1985, Hacking 1972); Duff 1986 e Hajek 2003 sostengono che è invalida una volta che le strategie miste sono atti (SEP, Pascal's Wager, Sez. 4, 5.4) | sì con il primo gruppo, per i due atti puri; il secondo verdetto è A0052 | https://www.gutenberg.org/ebooks/18269 (n. 233) ; https://www.penseesdepascal.fr/General/Infini.php (Laf. 418) ; https://plato.stanford.edu/entries/pascal-wager/ (Sez. 4, 5.4) |
| A0051 (era K24) | L'obiezione dei molti dèi: Diderot, "Un iman en peut dire tout autant que Pascal"; due religioni incompatibili, ciascuna delle quali promette una ricompensa infinita ai propri credenti | con probabilità positiva per entrambe, entrambe le puntate hanno valore atteso infinito (`many_gods_both_infinite`), nessuna scommessa è strettamente la migliore (`many_gods_no_strict_best`), e la regola di decisione, come unico fondamento di un obbligo, non richiede nulla (`many_gods_rule_selects_nothing`): la scommessa non seleziona più un'unica puntata. Una premessa di spareggio (scommettere sul dio più probabile) dà una risposta unica (`many_gods_tiebreak_valid`, VALID con essa) | "by parallel reasoning we can 'show' that rationality requires believing in various incompatible theistic hypotheses"; "there may be ties among the expected utilities--all infinite"; il principio di spareggio di Schlesinger "is not found in the Wager itself" (SEP, Sez. 5.1) | sì (verdetto informale); lavoro formale NUOVO | https://fr.wikisource.org/wiki/Pens%C3%A9es_philosophiques/Addition_aux_Pens%C3%A9es_philosophiques (LIX) ; https://plato.stanford.edu/entries/pascal-wager/ (Sez. 5.1) |
| A0052 (era K25) | Hajek, "Waging War on Pascal's Wager" (2003): strategie miste, "you toss a fair coin, and wager for God if the coin lands heads" | VALID nella codifica: una strategia che scommette su Dio con una qualsiasi probabilità positiva ha valore atteso infinito (`hajek_mixed_infinite`), quindi scommettere senza riserve non è strettamente migliore di ogni strategia mista (`hajek_wholehearted_not_favoured`); le premesse decisive sono la probabilità positiva e l'infinito assorbente dell'aritmetica | Hajek: l'aspettativa della strategia del lancio della moneta "is infinite"; "Nothing in his argument favors wagering for God over all of these alternative strategies"; "the Wager is simply invalid" (Sez. 1, 3.1); SEP Sez. 5.4 | sì (verdetto pubblicato, da una codifica indipendente) | https://doi.org/10.1215/00318108-112-1-27 (Sez. 3.1; copia aperta http://hdl.handle.net/1885/55737) ; https://plato.stanford.edu/entries/pascal-wager/ (Sez. 5.4) |
| A0053 (era K26) | Descartes, Discorso IV, "je pense, donc je suis"; Principi I.7 e I.10 ("in order to think it is necessary to be"), letto come inferenza | VALID nella logica classica (`cogito_classical`), dove "io esisto" non richiede alcuna premessa (`cogito_classical_needs_no_thought`): la logica presuppone che il nome "io" denoti. INVALID in una logica libera: un nome non denotante di cui vale "pensa" (`cogito_free_invalid`). VALID lì con `whatever_thinks_exists` (Principi I.10) (`cogito_free_valid`); nella logica libera negativa del Core quella premessa è "pensa è atomico" (`cogito_negative_free`) | Hintikka 1962, Sez. 4: la dimostrabilità di "B(a) -> (Ex)(x = a)" "does not depend on the attribute B at all" (l'"ambulo, ergo sum" di Gassendi); le logiche usuali poggiano su "existential presuppositions"; in una logica senza di esse "this we cannot do" ("Hamlet did think a great many things; does it follow that he existed?") | sì (verdetto pubblicato, da una codifica indipendente) | https://www.gutenberg.org/ebooks/13846 (IV) ; https://www.gutenberg.org/ebooks/4391 (I.7, I.10) ; https://doi.org/10.2307/2183678 (Sez. 4; ristampa Doney, W. (ed.) (1967), Descartes: A Collection of Critical Essays, Anchor Books) |
| A0054 (era K27) | Lichtenberg: "Es denkt, sollte man sagen, so wie man sagt: es blitzt. Zu sagen cogito, ist schon zu viel, so bald man es durch Ich denke uebersetzt" | INVALID: da "si verifica un pensare" a "c'è un pensante", controesempio con un pensiero e nessun soggetto (`lichtenberg_invalid`); VALID con `every_thought_has_thinker` (`lichtenberg_valid_with_thinker`); anche con essa, non segue un unico soggetto di TUTTI i pensieri: scambio di quantificatori, Core (`lichtenberg_no_single_subject`) | "cogito" è già troppo una volta tradotto come "io penso" (Lichtenberg); Russell, che riecheggia questa obiezione a Descartes: "the word 'I' is really illegitimate" (1945, in SEP "Descartes' Epistemology", Sez. 4.1); sull'unico soggetto, di cui l'appunto di Lichtenberg non parla, Russell 1912, cap. 2: il vedere un colore "does not of itself involve that more or less permanent person whom we call 'I'" | sì (verdetto informale); scritto indipendentemente, un file Lean 4 di formal-logos dà gli stessi verdetti (si vedano le note) | https://archive.org/details/vermischteschrif02lichuoft (vol. 2, p. 96) ; https://plato.stanford.edu/entries/descartes-epistemology/ (Sez. 4.1) ; https://www.gutenberg.org/ebooks/5827 (cap. 2) |
| A0055 (era K28) | Kant, Critica della ragion pura B410-411, il primo paralogismo (sostanzialità): "That which cannot be cogitated otherwise than as subject ... is therefore substance. A thinking being ... cannot be cogitated otherwise than as subject. Therefore it exists also as such, that is, as substance" | VALID se "soggetto" ha un solo senso in entrambe le premesse (`paralogism_univocal_valid`); INVALID con il soggetto reale nella maggiore e il soggetto logico del pensiero nella minore, controesempio (`paralogism_equivocation_invalid`); la FORMA a due sensi confutata da `equivocation_invalid` del Core (`paralogism_form_invalid`), lo stesso teorema di N5; VALID solo con il ponte "un soggetto logico è un soggetto reale" (`paralogism_bridge_valid`) | "the conclusion is here arrived at by a Sophisma figurae dictionis"; "Thought is taken in the two premisses in two totally different senses" (Kant, B411 e nota); attraverso l'"io" "nothing further is represented than a transcendental subject of the thoughts = X" (A346=B404, citato nella SEP, Sez. 4.4) | sì (verdetto di Kant stesso, informale); lavoro formale NUOVO | https://www.gutenberg.org/ebooks/4280 (B410-411) ; https://plato.stanford.edu/entries/kant-mind/ (Sez. 4.4) |
| A0056 (era K29) | Hintikka 1962, la lettura performativa: "io non esisto" è "existentially inconsistent" per chi lo proferisce; Meditazione II, "ego sum, ego existo, quoties a me profertur ... necessario esse verum" | VALID: con `utterer_exists` (chiunque proferisca in un contesto vi esiste) "io non esisto" è falso in ogni contesto in cui è proferito (`hintikka_self_defeating`); CONSISTENT: un contesto in cui nessuno lo proferisce ed è vero (`hintikka_not_logically_false`), e un modello con un proferimento effettivo (`hintikka_premises_consistent`); INVALID dalla performance a "chi proferisce è una sostanza", controesempio (`hintikka_not_substance`, si veda A0055) | gli enunciati "Descartes does not exist" e simili sono "not inconsistent"; "None of them is false for logical reasons alone"; l'inconsistenza è "of performatory (performative) character" (Hintikka, Sez. 6); SEP: "the statement that 'I do not exist' is not logically incoherent" (Sez. 4.1) | sì (verdetto informale pubblicato); lavoro formale NUOVO | https://doi.org/10.2307/2183678 (Sez. 6) ; https://www.gutenberg.org/ebooks/23306 (Meditatio II) ; https://plato.stanford.edu/entries/descartes-epistemology/ (Sez. 4.1) |
| A0057 (era K30) | Hegel, Lineamenti di filosofia del diritto par. 135 annotazione, l'obiezione del formalismo vuoto: "The rule that there should be no private property contains of itself no contradiction ... Only if it is really fixed and assumed that private property and human life should exist and be respected, is it a contradiction to commit theft or murder"; ricostruzione: Freyenhagen 2011, tesi 3 ("false positives") | CONSISTENT: nella codifica di A0036, la massima "agisci in modo che non vi sia proprietà privata" (`no_property_passes`) e il furto descritto senza l'istituzione (`theft_passes_test`) non sono autodistruttivi, quindi il test da solo non li esclude; VALID con le premesse di contenuto `owning_needs_property` e `universal_theft_abolishes`, mediante la dimostrazione di A0036 (`theft_prohibited_with_property`); modello: lo stesso atto descritto con e senza l'istituzione riceve due verdetti, come in A0038 (`theft_description_changes_verdict`) | "immoral acts could successfully pass the test"; "without the premise that property is a morally permissible institution and theft morally problematic", nulla contraddice la massima (Freyenhagen 2011, Sez. I e II); replica kantiana lì riportata: l'agente che usa un'istituzione la accetta già | sì (verdetto informale pubblicato); lavoro formale NUOVO; avvertenza interpretativa | https://archive.org/details/cu31924014578979 (par. 135, pp. 128-129) ; https://doi.org/10.1017/S0263523200000215 |
| A0058 (era K31) | Hegel, Scienza della logica, Dottrina dell'essenza, Annotazione 3 sulla contraddizione: "Alle Dinge sind an sich selbst widersprechend"; il movimento "der daseyende Widerspruch selbst"; l'obiezione di Popper dall'esplosione e la lettura dialeteista di Priest | VALID: esplosione classica, p e non p implicano qualsiasi q (`explosion_classical`, Core `inconsistent_entails`); con due valori nessuna contraddizione è vera (`bivalent_no_contradiction`); CONSISTENT: in LP, p = b e q = f rendono designati p e non p e q no (`lp_contradiction_without_explosion`), "p e non p" stesso designato (`lp_contradiction_designated`); VALID: senza il valore b l'esplosione ritorna (`lp_explodes_without_gluts`) | SEP "Paraconsistent Logic", Sez. 3.6: "In LP, ECQ is invalid. To see this, we assign b to p and f to q"; Priest: l'esplosione segue "only if we presuppose that the law of non-contradiction is correct, which is just what Hegel denies" (SEP "Hegel's Dialectics", Sez. 4) | sì (controesempio pubblicato riprodotto); lettura dialeteista di Hegel contestata (Wandschneider, Inoue, Duesing) | https://www.gutenberg.org/ebooks/6729 (Libro II, cap. 2, C, Anm. 3) ; https://plato.stanford.edu/entries/logic-paraconsistent/ (Sez. 3.6) ; https://plato.stanford.edu/entries/hegel-dialectics/ (Sez. 4) |
| A0059 (era K32) | Nietzsche, l'eterno ritorno come argomento cosmologico (appunti, La volontà di potenza par. 1066: "a calculable number of combinations ... every possible combination must once have been realised ... an infinite number of times"); il controesempio di Simmel (1907): tre ruote, la terza a 1/pi della velocità della prima | VALID: un numero finito di stati, un tempo infinito e una legge deterministica danno uno stato che ricorre (`recurrence`, per `pigeonhole`) e una serie che si ripete per sempre (`recurrence_forever`); INVALID senza un numero finito di stati, una legge iniettiva sui numeri naturali (`infinite_states_no_recurrence`); INVALID con un numero finito di ELEMENTI: le tre ruote di Simmel non tornano mai alla configurazione allineata (`simmel_three_wheels`); INVALID che lo stato presente ritorni, legge costante su due stati (`present_need_not_return`) | Simmel: "die Lage der drei Punkte ... kann in alle Ewigkeit nicht wiederkehren"; Kaufmann: "a very elegant refutation of Nietzsche's attempted proof"; la formalizzazione in Lean 4 di Arrowood (Mathlib): `eventually_periodic` su un tipo finito, `infinite_needed` (`Nat.succ`), `reversible_needed` | sì (verdetto informale pubblicato e una formalizzazione verificata a macchina, da una codifica indipendente); avvertenza interpretativa | https://www.gutenberg.org/ebooks/52915 (par. 1066) ; https://archive.org/details/schopenhauerundn00simm (pp. 250-251) ; https://github.com/drewarrowood/nietzsche-lean-eternal-return |
| A0060 (era K33) | Nietzsche, Genealogia della morale, prefazione par. 6 ("a critique of moral values ... for this purpose a knowledge is necessary of the conditions and circumstances out of which these values grew"), e l'obiezione al passo dall'origine di un valore alla sua invalidità, che è di Nietzsche stesso, contro precedenti storici della morale (La gaia scienza 345) | INVALID: da "ha avuto origine dal motivo M" a "non valido", controesempio (`genealogy_invalid`); VALID con `origin_defeats_validity` (`genealogy_valid_with_bridge`), oppure con le due premesse di Leiter, l'origine come indizio di effetti dannosi e il danno che annulla il valore (`genealogy_valid_via_effects`); VALID verso "ingiustificato" con una premessa di tracciamento della verità, la lettura di Kail (`genealogy_epistemic`); INVALID da "ingiustificato" a "non valido" (`debunked_may_be_valid`) | Nietzsche, dei più sottili ("the more subtle") tra quegli storici: "they think that just by so doing they have criticised the morality itself"; "A morality could even have grown out of an error: but with this knowledge the problem of its worth would not even be touched" (La gaia scienza 345); per le credenze, la fallacia genetica consiste nel "to falsely suppose that there is a general entailment from a belief's origin to its truth-value" (Srinivasan 2019, Sez. 1, a proposito di Senofane e degli dèi greci, non della Genealogia) | sì (verdetto informale pubblicato); lavoro formale NUOVO; avvertenza interpretativa | https://www.gutenberg.org/ebooks/52319 (prefazione 6) ; https://www.gutenberg.org/ebooks/52881 (par. 345) ; https://doi.org/10.1093/arisoc/aoz009 (https://ora.ox.ac.uk/objects/uuid:9c45952e-b00f-4da7-8059-3893116bf999) |
| A0061 (era K34) | Nietzsche, appunti del 1886-87 (La volontà di potenza par. 481): "facts are precisely what is lacking, all that exists consists of interpretations"; l'obiezione dell'autoconfutazione | INCONSISTENT: ogni tesi un'interpretazione, nessuna interpretazione vera, e la tesi rivendicata come vera (`strong_perspectivism_inconsistent`); CONSISTENT senza la pretesa di verità (`strong_without_truth_claim`); CONSISTENT: la tesi più debole "nessuna tesi è vera indipendentemente da una prospettiva", applicata a se stessa, con la tesi vera da una prospettiva (`weak_perspectivism_consistent`); INCONSISTENT se la tesi più debole è rivendicata come vera da ogni prospettiva (`weak_claimed_absolutely_inconsistent`) | "If it is supposed to be true that there is no truth, then there is apparently a truth after all" (Clark 1990, p. 3, il problema dell'autoriferimento); "Perspectivism is, of course, a perspectival truth, but this does not imply that any competing claim is also true" (Clark 1990, p. 158) | sì (verdetti informali pubblicati di entrambe le letture); lavoro formale NUOVO; avvertenza interpretativa | https://www.gutenberg.org/ebooks/52915 (par. 481) ; https://www.gutenberg.org/ebooks/4363 (par. 22) ; https://doi.org/10.1017/CBO9780511624728 (pp. 3, 151-158) |
| A0062 (era K35) | Frege, Grundgesetze I, Legge fondamentale V per i concetti: l'estensione di F è l'estensione di G se e solo se sotto entrambi cadono gli stessi oggetti; la lettera di Russell del 16 giugno 1902: "Let w be the predicate of being a predicate that cannot be predicated of itself ... there is no class (as a whole) of those classes which, as wholes, are not members of themselves" | INCONSISTENT: la Legge fondamentale V con le estensioni come oggetti dello stesso dominio (`basic_law_V_inconsistent`, prima derivazione di Frege, Core `no_extension_map`); la sola metà Vb (`law_Vb_inconsistent`); la classe di Russell da Vb mediante la Legge delle estensioni (`law_of_extensions`, `russell_class`); la versione per predicati con comprensione illimitata (`russell_predicate`, Core `no_surjection`); CONSISTENT: Va da sola, un oggetto (`law_Va_alone_consistent`) | Le due derivazioni di Frege nell'Appendice (SEP "Frege's Theorem", Sez. 2.5-2.6); Mathlib `Function.cantor_injective`: nessuna `f : Set a -> a` iniettiva; Metamath `ru` | sì (verdetto pubblicato e versioni verificate a macchina del suo nucleo, da una codifica indipendente) | https://plato.stanford.edu/entries/russell-paradox/ (Sez. 2.4) ; https://plato.stanford.edu/entries/frege-theorem/ (Sez. 2.4-2.6) ; Geach, P. and Black, M. (eds.) (1952), Translations from the Philosophical Writings of Gottlob Frege, Blackwell (pp. 234-244) |
| A0063 (era K36) | Le riparazioni: una lettura tipata (estensioni un livello più su, Russell 1903, Appendice B, e la teoria dei tipi) e la via d'uscita di Frege, Appendice a Grundgesetze II: "The extension of one concept coincides with that of another when every object that falls under the first concept, except the extension of the first concept, falls under the second concept likewise" (V') | CONSISTENT: la Legge fondamentale V in entrambe le direzioni con le estensioni nel tipo `A -> Prop` (`typed_law_V_consistent`); INCONSISTENT: qualsiasi mappa iniettiva di ritorno dai concetti agli oggetti (`collapse_types_inconsistent`, Core); VALID: dopo V' nessun oggetto è membro di se stesso (`way_out_no_self_membership`); CONSISTENT: V' con un oggetto (`way_out_one_object`); INCONSISTENT: la metà da sinistra a destra di V' con una mappa iniettiva che sposta ogni oggetto (`way_out_inconsistent_with_derangement`), quindi con esattamente due oggetti (`way_out_two_objects`) | (V') "is not satisfiable in a domain containing more than two elements", "satisfied in a domain of only one element", nel sistema di Frege "satisfiable only by at most one element" (Cook 2019, come riportato nella SEP "Russell's Paradox", supplemento); Quine 1955; Geach 1956 | sì per uno e per due oggetti; il caso generale (ogni dominio con due o più oggetti) non riprodotto | https://plato.stanford.edu/entries/russell-paradox/supplement.html ; Geach, P. and Black, M. (eds.) (1952), Translations from the Philosophical Writings of Gottlob Frege, Blackwell (p. 243) |
| A0064 (era K37) | Hilbert, Die Grundlagen der Mathematik (1928): "Dieses Tertium non datur dem Mathematiker zu nehmen, waere etwa, wie wenn man dem Astronomen das Fernrohr oder dem Boxer den Gebrauch der Faeuste untersagen wollte" | VALID con il terzo escluso: in Lean `lem_lean`, `dne_lean`, `exists_by_cases_lean` (assioma `Classical.choice`); nel calcolo oggetto NK il terzo escluso è una regola (`nk_lem`) e l'eliminazione della doppia negazione è derivabile (`nk_dne`); CONSISTENT: NK non deriva il falso, corretto per i valori zero e uno (`nk_sound_bool`, `nk_consistent`) | la logica intuizionista è "classical logic without the Aristotelian law of excluded middle ... or the classical law of double negation elimination" (SEP "Intuitionistic Logic", Sez. 1) | sì (verdetto informale pubblicato); lavoro formale NUOVO per il calcolo | https://archive.org/details/hilbert-1928-die-grundlagen-der-mathematik ; https://plato.stanford.edu/entries/logic-intuitionistic/ (Sez. 1) |
| A0065 (era K38) | Brouwer, "De onbetrouwbaarheid der logische principes" (1908), p. 157: "in oneindige systemen het principium tertii exclusi vooralsnog niet betrouwbaar is" (nei sistemi infiniti il principio del terzo escluso non è, per ora, affidabile; traduzione inglese di van Atten e Sundholm: "in infinite systems the principium tertii exclusi is as yet not reliable"); eppure "one can never, in unjustified application, be blocked by a contradiction" | INVALID in NJ (deduzione naturale intuizionista): il terzo escluso (`nj_not_lem`), l'eliminazione della doppia negazione (`nj_not_dne`), la dimostrazione per casi di A0064 (`nj_not_by_cases`); controesempio: la catena di Heyting a tre elementi, l'atomo a metà, NJ corretto per essa (`nj_sound`); VALID in NJ e in Lean senza alcun assioma: "non non (p o non p)" (`nj_not_not_lem`, `not_not_em_lean`), l'esistenza per casi una volta deciso Q (`exists_of_decided_lean`) | "the Kripke model with K = {k, k', k''} ... with P true only at k', shows that both P or not P and not P or not not P are unprovable" (SEP "Intuitionistic Logic", Sez. 5.2); che il principio non sia valido ("not valid") ma nemmeno falso, con la formula "non non (A o non A)", è la formulazione che van Atten dà di Brouwer 1908 (SEP "The Development of Intuitionistic Logic", Sez. 2.4); Lean 3 `no_lem` (Bentzen, Chen, Guo) | sì (verdetto pubblicato e un controesempio verificato a macchina, da una codifica indipendente) | https://arxiv.org/abs/1511.01113 ; https://plato.stanford.edu/entries/intuitionistic-logic-development/ (Sez. 2.4) ; https://plato.stanford.edu/entries/logic-intuitionistic/ (Sez. 5.2) ; https://github.com/bbentzen/ipl |
| A0066 (era K39) | L'argomento dalla prescienza divina: "Dio sa in anticipo che farò A; ciò che Dio sa è necessariamente vero; dunque faccio necessariamente A; dunque non sono libero"; Lutero, De servo arbitrio (1525): "if God foreknew that Judas would be a traitor, Judas necessarily became a traitor" | INVALID con l'infallibilità come necessità della conseguenza, Box (sapeva -> fa): controesempio in S5 (`consequence_reading_invalid`, Core `consequence_not_consequent`); VALID con la necessità del conseguente (`consequent_reading_valid`), con la conoscenza di Dio immutabile (`immutability_valid`, Lutero) o con il Principio della necessità del passato (`fixity_valid`), mediante il Trasferimento della necessità (assioma K); VALID: con il Principio delle possibilità alternative, non libero (`theological_fatalism_valid`) | "there is a consensus that this argument or something close to it is valid" (SEP "Foreknowledge and Free Will", Sez. 1, Basic Argument, premesse 1-10); Lean 4 REL_05 Proposizione 3.1 (`fatalism_valid`) | sì (verdetto informale pubblicato e una versione verificata a macchina, da una codifica indipendente); la fallacia di ambito è lavoro formale nuovo | https://plato.stanford.edu/entries/free-will-foreknowledge/ (Sez. 1) ; https://archive.org/details/martinlutheronth00luthuoft (Parte I Sez. X-XI, pp. 32-35; Parte IV Sez. XVIII, pp. 283-284) ; https://github.com/SituationistAI/philosophy/blob/main/lean/Philosophy/REL/REL_05.lean |
| A0067 (era K40) | Le repliche: Erasmo, De libero arbitrio (1524): gli scolastici "recipiunt necessitatem consequentiae, consequentis necessitatem rejiciunt", e "Quid si mutasset? Non fuisset falsa Dei praescientia"; Boezio, Consolazione V, prosa 6: "two necessities - one simple ... the other conditioned"; Ockham: la necessità del passato non copre le credenze passate di Dio | INVALID: la necessità condizionata non dà la necessità semplice (`boethius_conditioned_not_simple`); CONSISTENT: prescienza, infallibilità, onniscienza e capacità di agire altrimenti (`foreknowledge_and_alternatives_consistent`), e lì la prescienza di Dio non è necessaria (`foreknowledge_not_necessary_in_model`); INCONSISTENT: fissità, prescienza infallibile e capacità di agire altrimenti (`fixity_inconsistent_with_alternatives`) | Ockham "rejected premise (2)" (SEP, Sez. 1 e 3.1); Lean 4 REL_05 Corollario 3.3 (`fatalist_premise_false`) e Proposizione 3.5 (`consistent`) | sì (verdetti informali pubblicati e una versione verificata a macchina, da una codifica indipendente) | https://www.gutenberg.org/ebooks/14328 (Libro V, prosa 6) ; https://archive.org/details/roterodamvs-erasmus-opera-omnia-1-10 (vol. IX, col. 1232) ; https://plato.stanford.edu/entries/free-will-foreknowledge/ (Sez. 1, 2.3, 3.1) |
| A0068 (era K41) | Platone, Eutifrone 10a: "whether the pious or holy is beloved by the gods because it is holy, or holy because it is beloved of the gods"; l'argomento di Socrate 10a-11b; il dilemma moderno: fondamenti arbitrari o uno standard indipendente da Dio | INCONSISTENT: amato perché santo, ciò che è caro agli dèi non amato perché caro agli dèi, santo IDENTICO a caro agli dèi (`socrates_identity_inconsistent`); CONSISTENT con i due soltanto coestensivi (`socrates_coextension_consistent`); VALID: il dilemma data l'esaustività (`euthyphro_dilemma_valid`); VALID: il corno della volontà dà arbitrarietà se la volontà avrebbe potuto scegliere altrimenti (`will_horn_arbitrary`) | "morality either rests on arbitrary foundations, or God is not the source of ethics and is subject to an external moral law" (IEP "Divine Command Theory", Sez. 3); formal-logos `hornsCoverFromDistinctness`: la copertura richiede premesse aggiuntive | sì per il dilemma (verdetto informale pubblicato e una versione verificata a macchina); l'argomento di Socrate è lavoro formale nuovo | https://www.gutenberg.org/ebooks/1642 ; https://iep.utm.edu/divine-command-theory/ (Sez. 3, 4.a) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Ethics/EuthyphroDilemma.lean |
| A0069 (era K42) | La terza via: la bontà fondata nella natura di Dio, non nella sua volontà né in uno standard indipendente; Dio "acts according to his necessarily good character" (Alston 1990; Adams 1987, come riportato nella IEP, Sez. 4.c); l'obiezione che l'arbitrarietà ritorna per la natura | VALID: con la bontà che segue la natura e la natura necessaria, un atto contrario alla natura non è buono in alcun mondo (`nature_not_arbitrary`); CONSISTENT: la terza via, esaustività falsa, nessuno dei due costi (`third_way_consistent`); VALID: se la natura avesse potuto essere diversa, l'arbitrarietà ritorna (`relocated_arbitrariness`) | Alston: "it is no more arbitrary to invoke God as the supreme moral standard than it is to invoke some supreme moral principle" (IEP, Sez. 4.c); formal-logos `neitherHornFromIdentity` e il modello `contingentNature` | sì (verdetti informali pubblicati e una versione verificata a macchina, da una codifica indipendente e più grossolana) | https://iep.utm.edu/divine-command-theory/ (Sez. 4.c) ; https://plato.stanford.edu/entries/voluntarism-theological/ (Sez. 3.2) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Ethics/Euthyphro/Solution.lean |
| A0070 (era K43) | Copleston, dibattito alla BBC con Russell (1948), "Leibniz's argument from 'Contingency'": "this reason, the totality of objects, must have a reason external to itself ... we must come to a being which contains within itself the reason for its own existence, that is to say, which cannot not-exist" | VALID, lettura della totalità: `something_contingent`, `psr_whole` (se ci sono enti contingenti, un ente è la ragione di tutti loro) e `no_self_reason` (nessun ente contingente è ragione di se stesso) danno un ente non contingente che è la ragione di ogni ente contingente (`copleston_valid`); VALID, lettura della catena: ogni ente ha una ragione e nessun regresso all'infinito di ragioni per altro (buona fondatezza del Core) danno un ente che è ragione di se stesso (`copleston_regress_valid`); INVALID senza l'assenza di regresso, la catena n + 1 (`regress_without_end`); `psr_whole` decisiva, un modello in A0071 | SEP: i passi 1-7 "attempt to establish the existence of a necessary (non-contingent) being", la premessa 2 "invokes a moderate version of the Principle of Sufficient Reason"; formal-logos (Lean 4) `necessaryCause`: la copertura dei contingenti e una causa attuale esterna alle parti del tutto danno una causa necessaria, "no whole-level cause is inferred from member-level causal laws" | sì (verificato a macchina, da una codifica indipendente e più grossolana) | https://archive.org/details/dli.ernet.53996 (pp. 133-141) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sez. 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Causality/ContingentTotalityCause/Solution.lean |
| A0071 (era K44) | Le repliche di Russell: (a) "I should say that the universe is just there, and that's all"; "Every man who exists has a mother ... therefore the human race must have a mother, but obviously the human race hasn't a mother"; (b) "The word 'necessary' I should maintain, can only be applied significantly to propositions. And, in fact, only to such as are analytic" | (a) CONSISTENT: ogni ente contingente ha una ragione in un altro, la totalità non ne ha alcuna, nessun ente è non contingente (`russell_just_there`): la replica respinge `psr_whole`; INVALID: il passo della madre, lo scambio di quantificatori del Core (`russell_mother_invalid`); INVALID: la controreplica di Copleston "non può essere necessaria poiché ogni membro è contingente", il passo della Tertia via, A0034 (`copleston_whole_contingent_invalid`). (b) VALID: se ogni combinazione di cose esistenti è un mondo possibile, ogni ente è contingente (`russell_no_necessary_being`); INCONSISTENT: quello spazio di mondi con le premesse di A0070 (`russell_reading_inconsistent`); CONSISTENT: le premesse di A0070 con la necessità fattuale (`copleston_factual_necessity`) | SEP: Russell "denies that the universe needs an explanation (premise 2)"; il passaggio dalla contingenza delle parti a quella dell'universo "commits the Fallacy of Composition" (Russell), "an informal fallacy of content, not a formal fallacy"; Rowe 1975: ogni mondo possibile potrebbe contenere qualche ente contingente; Smart 1955: "necessario" si applica primariamente alle proposizioni; replica: "factual necessity" | sì (verdetti informali); lavoro formale NUOVO | https://archive.org/details/dli.ernet.53996 (pp. 134-140) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sez. 5.2, 5.5) |
| A0072 (era K45) | Leibniz, Terzo scritto sez. 5, Quarto scritto sez. 6 (1715-1716): con lo spazio assoluto, "why every thing was not placed the quite contrary way, for instance, by changing East into West" non avrebbe ragione, essendo i due stati "absolutely indiscernible"; Clarke, Seconda replica sez. 1, Terza replica sez. 2 ("mere will, without any thing external to influence it, is alone that sufficient reason"), Quarta replica sez. 5-6 ("Two things, by being exactly alike, do not cease to be two") | INCONSISTENT: `shift_preserves`, `absolute_space`, `created` e il `psr` contrastivo (`shift_psr_inconsistent`); INCONSISTENT: `shift_preserves`, `absolute_space` e `pii` (`shift_pii_inconsistent`, Core `pii_fixes_preserving_map`): spazio assoluto, PSR e PII insieme sono inconsistenti, per due dimostrazioni indipendenti; CONSISTENT: il modello di Clarke, spazio assoluto e scelta per mera volontà, il PSR contrastivo e il PII falsi (`clarke_model`); CONSISTENT: spazio relazionale con il PSR e il PII (`relational_model`), quindi `absolute_space` è decisiva | SEP: "the supposition of absolute space thus leads to a violation of the PSR" e "leads to a violation of the PII"; formal-logos (Lean 4): nessun selettore deterministico di configurazioni assolute a partire da dati relativi è covariante sotto tutte le traslazioni, un teorema che "does not refute Clarke or prove relationalism from PSR alone" | sì (verdetto informale pubblicato; analogo verificato a macchina con la covarianza al posto del PSR, da una codifica indipendente); la forma PII e il modello di Clarke sono lavoro formale NUOVO | https://archive.org/details/acollectionpape00leibgoog (pp. 37-39, 57-59, 73) ; https://plato.stanford.edu/entries/leibniz-physics/ (Sez. 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Space/TranslationBoundary/Solution.lean |
| A0073 (era K46) | Black, "The Identity of Indiscernibles" (Mind, 1952): "a universe where there are only two iron spheres, at a certain distance from each other, having the same diameter as each other, the same colour as each other, the same temperature as each other" (sintesi della SEP) | CONSISTENT: due sfere distinte che condividono ogni qualità della famiglia, inclusa quella relazionale "a quella distanza da una sfera", quindi il PII per quelle qualità fallisce (`black_spheres`, Core `twins_refute_pii`); CONSISTENT: le sfere sono debolmente discernibili (`black_weakly_discernible`); VALID: con "essere identico a x" contato come qualità il PII vale per sole ragioni logiche (`black_with_identity_qualities`, Core `pii_with_identity_trivial`) | SEP: "Black's spheres constitute a counterexample to both (PIIa) and (PIIb)", "the most influential argument against the Identity of Indiscernibles"; i critici negano che un tale mondo sia possibile (Hacking 1975); formal-logos (Lean 4): un modello finito "alla Black" in cui l'identità degli indiscernibili reali fallisce | sì (verdetto pubblicato, modello verificato a macchina, da una codifica indipendente) | https://plato.stanford.edu/entries/identity-indiscernible/ (Sez. 1, 3) ; https://doi.org/10.1093/mind/LXI.242.153 ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Causality/PureIndiscernibility.lean |
| A0074 (era K47) | Foot, "The Problem of Abortion and the Doctrine of the Double Effect" (Oxford Review 5, 1967): il conducente di un carrello fuori controllo può deviarlo da cinque persone su una, il chirurgo non può uccidere uno per cinque; la spiegazione di Foot: "the negative duty to refrain from causing injury is stricter than the positive duty to provide aid", la tesi di Thomson "(I) Killing one is worse than letting five die" (Thomson 1985, p. 1396); con i casi dello scambio e della passerella di Thomson | VALID: `dde_means` e `dde_side` (doppio effetto) danno scambio permesso, passerella vietata (`dde_common_verdicts`); VALID: `negative_duty` e `fewer_harm` danno conducente permesso, trapianto vietato (`foot_driver_and_transplant`); INCONSISTENT: `numbers` con il verdetto della passerella (`numbers_footbridge_inconsistent`); INCONSISTENT: `dde_means` con `numbers` sui fatti della passerella (`dde_numbers_inconsistent`); CONSISTENT: doppio effetto, lo spareggio e i quattro verdetti (`common_verdicts_model`) | SEP: "the difference in permissibility might seem to depend on whether the death of that person is a means to saving the five or a side effect"; formal-logos (Lean 4): il doppio effetto governa la triade comune, il verdetto della passerella esclude il consequenzialismo dell'atto; Govindarajulu e Bringsjord 2017 (automatico): scambio sì, spinta no | sì (verificato a macchina, da codifiche indipendenti) | https://openyls.law.yale.edu/handle/20.500.13051/16338 (pp. 1395-1396) ; https://plato.stanford.edu/entries/double-effect/ (Sez. 2, 4.5) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Ethics/Trolley.lean |
| A0075 (era K48) | Thomson, "Killing, Letting Die, and the Trolley Problem" (Monist 59, 1976), "The Trolley Problem" (Yale Law Journal 94, 1985): lo spettatore allo scambio "kills one" o "lets five die", eppure "may intervene", quindi "there is serious trouble for Mrs. Foot's thesis (I)" (p. 1397); la variante ad anello, in cui l'agente "needs the one" e "may proceed" (pp. 1402-1403); Fat Man (p. 1409); "Turning the Trolley" (Philosophy and Public Affairs 36, 2008): lo spettatore non può deviare il carrello | INCONSISTENT: `negative_duty` con `switch_permissible` (`bystander_refutes_thesis_one`); INCONSISTENT: `negative_duty` con `numbers` (`doing_numbers_inconsistent`); INCONSISTENT: `dde_means` con `loop_permissible` (`loop_refutes_means_ban`); VALID: `redirect` e `no_infringing` danno scambio e anello permessi, passerella vietata (`thomson_1985_verdicts`); VALID: `no_imposing` vieta scambio e spinta (`thomson_2008_switch_forbidden`); CONSISTENT: l'insieme di premesse del 2008 con lo scambio vietato (`thomson_2008_model`) | SEP (fare e lasciar accadere): lo spettatore "undermines Foot's claim that the difference between doing and allowing explains our intuitions"; Thomson 2008 "changed her mind"; SEP (doppio effetto): McIntyre 2001 respinge che il doppio effetto spieghi lo scambio; formal-logos: il non uccidere escluso dal verdetto dello scambio, sull'anello il doppio effetto (lettura causale) vieta e la deviazione permette; ZTL: `bridges_refuted_pair` | sì (verificato a macchina, da codifiche indipendenti); l'insieme di premesse del 2008 è lavoro formale NUOVO | https://openyls.law.yale.edu/handle/20.500.13051/16338 (pp. 1397-1409) ; https://plato.stanford.edu/entries/doing-allowing/ (Sez. 3) ; https://doi.org/10.1111/j.1088-4963.2008.00144.x ; https://pmc.ncbi.nlm.nih.gov/articles/PMC9232450/ |
| A0076 (era K49) | Searle, "Minds, brains, and programs" (Behavioral and Brain Sciences 3, 1980, pp. 417-457): "I have inputs and outputs that are indistinguishable from those of the native Chinese speaker ... but I still understand nothing" (p. 418); il sillogismo di Minds, Brains and Science (1984, cap. 2): "Syntax is not sufficient for semantics", i programmi "entirely defined by their formal, or syntactical, structure", "Minds have mental contents", quindi "No computer program by itself is sufficient to give a system a mind"; risposte alla replica del sistema (p. 419) e alla replica del robot (p. 420) | VALID: `programs_formal`, `minds_semantic`, `syntax_not_semantics` danno "eseguire il programma non è sufficiente per una mente" (`searle_syllogism`, Core `sufficient_trans`); INCONSISTENT: `strong_ai`, `room_runs`, `room_verdict` (`strong_ai_room_inconsistent`); INCONSISTENT: l'IA forte con il sistema interiorizzato e `inherit` (`searle_internalized_inconsistent`); VALID: la stanza del robot confuta il programma con un corpo robotico come sufficiente, e quindi il programma da solo (`searle_robot_room`, Core `insufficient_weaken`) | SEP: l'argomento ristretto come reductio, "Therefore Strong AI is false"; l'argomento a tre premesse del 1984; formal-logos (Lean 4): la stanza confuta il funzionalismo del programma con l'identificazione del portatore, o con interiorizzazione ed ereditarietà | sì (verificato a macchina per la stanza e l'interiorizzazione, da una codifica indipendente); il sillogismo e la stanza del robot sono lavoro formale NUOVO | https://doi.org/10.1017/S0140525X00005756 (pp. 417-420) ; Searle, J. (1984), Minds, Brains and Science, Harvard University Press (cap. 2) ; https://plato.stanford.edu/entries/chinese-room/ (Sez. 3, 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Alternatives/ChineseRoom.lean |
| A0077 (era K50) | Le repliche: la replica del sistema ("understanding is not being ascribed to the mere individual; rather it is being ascribed to this whole system", Searle 1980, p. 419), Dennett ("Searle has confused different levels of explanation (and attribution). I understand English; my brain doesn't", BBS 3, 1980, p. 429), Hofstadter (BBS 3, p. 433); la replica della mente virtuale (Cole 1991, SEP); la replica del robot (p. 420; Dennett, Boden, Fodor, Harnad, SEP) | CONSISTENT: l'IA forte e il verdetto della stanza con l'uomo che non è il soggetto che esegue il programma; `syntax_not_semantics` lì fallisce (`systems_reply_model`); CONSISTENT: l'IA forte, l'interiorizzazione e il verdetto della stanza con `inherit` falso (`virtual_mind_model`); CONSISTENT: tutte e tre le premesse del sillogismo e la sua conclusione, il verdetto della stanza, e il programma con radicamento causale sufficiente; fallisce solo `robot_verdict` (`robot_reply_model`) | SEP: la replica del sistema sostiene che "while the man running the program does not understand Chinese, the system as a whole does"; la replica del robot "can agree with Searle that syntax and internal connections in isolation from the world are insufficient for semantics"; formal-logos: un modello congiunto della replica del sistema con l'interiorizzazione vera e l'ereditarietà e l'identificazione del portatore false | sì (verificato a macchina per la replica del sistema, da una codifica indipendente); il modello della replica del robot è lavoro formale NUOVO | https://doi.org/10.1017/S0140525X00005756 (pp. 419-420, 428-430, 433-434) ; https://plato.stanford.edu/entries/chinese-room/ (Sez. 4.1, 4.1.1, 4.2) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Alternatives/ChineseRoom/Solution.lean |
| A0078 (era K51) | Turing, "Computing Machinery and Intelligence" (Mind 59, 1950): "Can machines think?" sostituita dalla domanda se una macchina "can be made to play satisfactorily the part of A in the imitation game" (p. 442); risposte all'argomento della coscienza di Jefferson ("It is in fact the solipsist point of view", p. 446) e all'obiezione di Lady Lovelace ("the growth of the seed planted in him by teaching", p. 450); Searle 1980 contro "the adequacy of the Turing test" (p. 419); non uno scambio storico | INCONSISTENT: `criterion` (superare il test è sufficiente per pensare), `thinking_needs_understanding`, `room_passes`, `room_verdict` (`turing_room_inconsistent`); CONSISTENT: la parte di Turing, la stanza comprende (`turing_model`); CONSISTENT: la parte di Searle, il criterio fallisce (`searle_model`); CONSISTENT: il criterio nella lettura nomica con la stanza (`nomic_reading_model`); VALID: lo standard di Jefferson porta al solipsismo (`jefferson_solipsism`); VALID: la premessa di Lovelace si applica alle persone istruite (`lovelace_parity`) | SEP (test di Turing): la stanza è un'obiezione al test solo nella lettura secondo cui esso dà "logically sufficient conditions", poiché "it may be that it is not nomically possible to provide any 'hand simulation' of intelligence"; nessuna formalizzazione verificata a macchina trovata | sì (verdetto informale pubblicato); lavoro formale NUOVO | https://doi.org/10.1093/mind/LIX.236.433 (pp. 442, 446, 450) ; https://doi.org/10.1093/mind/LIX.236.433 ; https://plato.stanford.edu/entries/turing-test/ (Sez. 4.2, 6) ; https://doi.org/10.1017/S0140525X00005756 (p. 419) |
| A0079 (era K52) | Wittgenstein, Tractatus Logico-Philosophicus (1921): "Most propositions and questions, that have been written about philosophical matters, are not false, but senseless" (4.003); "Propositions can be true or false only by being pictures of the reality" (4.06); le proposizioni "cannot represent ... the logical form" (4.12); "My propositions are elucidatory in this way: he who understands me finally recognizes them as senseless" (6.54); Prefazione: "the truth of the thoughts communicated here seems to me unassailable and definitive" | VALID: `criterion` e `book_not_pictures` rendono insensata ogni proposizione del libro (`book_nonsensical`); INCONSISTENT: con `truth_needs_sense`, `crit_in_book` e `crit_true` (`doctrinal_reading_inconsistent`, Core `self_application`, lo schema di A0061) | SEP: nelle letture più recenti il Tractatus "does not point at ineffable truths", prendendo "seriously Wittgenstein's words in 6.54"; gli enunciati interni al testo e sul testo "give rise to interpretative conundrums"; una formalizzazione in Lean 4 del Tractatus (ckitidle) classifica 4.003, 6.53 e 6.54 come delucidazioni fuori dal suo ambito | sì (verdetto informale pubblicato); lavoro formale NUOVO | https://people.umass.edu/klement/tlp/tlp.html (Prefazione, 4.003, 4.06, 4.12, 6.53, 6.54) ; https://plato.stanford.edu/entries/wittgenstein/ (Sez. 2.4) ; https://github.com/ckitidle/lean-tractatus-logico-philosophicus |
| A0080 (era K53) | La scala (6.54): la lettura risoluta (Diamond, "Throwing Away the Ladder", Philosophy 63, 1988; Conant): le proposizioni sono delucidazioni "to be taken to be real nonsense", conservare qualcosa "we gesture at" è "chickening out"; la lettura tradizionale: nonsenso che mostra "the inexpressible" (6.522), "What can be shown cannot be said" (4.1212) | CONSISTENT: la lettura risoluta, criterio, libro che non raffigura, verità che richiede senso, il criterio una delucidazione e non vero (`resolute_model`); CONSISTENT: la lettura tradizionale con il mostrare tenuto separato dalla verità (`traditional_model`); INCONSISTENT: qualcosa di mostrato e vero nel senso di 4.06, con 4.06 e 4.1212 (`ineffable_truth_inconsistent`) | I tre impegni delle letture risolute secondo Bronzo, tra cui "The propositions of the book that the reader is asked to recognize as nonsensical do not convey ineffable insights"; Diamond: "chickening out" (entrambi come citati da Boongaling 2020) | sì (verdetti informali pubblicati); lavoro formale NUOVO | https://doi.org/10.1017/S0031819100043102 ; https://doi.org/10.5007/1808-1711.2020v24n3p603 ; https://plato.stanford.edu/entries/wittgenstein/ (Sez. 2.4) |
| A0081 (era K54) | Turing nelle Lezioni sui fondamenti della matematica di Wittgenstein, Cambridge 1939 (a cura di Diamond, 1976): "The real harm will not come in unless there is an application, in which case a bridge may fall down or something of that sort" (LFM 211); "You cannot be confident about applying your calculus until you know that there is no hidden contradiction in it" (LFM 217); anche senza la regola ex falso un enunciato arbitrario può essere derivato da una contraddizione (LFM 220, come riportato) | VALID: esplosione classica, "il ponte sta in piedi" da p e non p (`turing_explosion`, Core `inconsistent_entails`); VALID: `or_intro` e `ds` danno l'esplosione (`lewis_explosion`); VALID: `explosive`, `hidden` e un enunciato falso danno una falsità derivabile (`hidden_contradiction_unsound`) | Berg Matthiasson 2020: le due obiezioni di Turing sono "(a) even if we abandon the ex falso-rule, it is still possible to derive an arbitrary statement from a contradiction (LFM XXIII, 220) and (b) a contradiction might give us trouble in practice ... (LFM XXII, 211)"; Chihara si schiera con Turing (come lì riportato) | sì (verdetti informali pubblicati); lavoro formale NUOVO | https://doi.org/10.1080/09608788.2020.1815646 ; https://doi.org/10.1111/phin.12417 ; https://research-repository.st-andrews.ac.uk/bitstream/10023/25131/1/Matthi_asson_Wittgenstein_Turing.pdf |
| A0082 (era K55) | Wittgenstein, LFM 209: "One may say, 'From a contradiction everything would follow.' The reply to that is: Well then, don't draw any conclusions from a contradiction; make that a rule"; LFM 217: "does it do any harm while it is - as you might say - hidden?"; letto con la LP di Priest | CONSISTENT: in LP p := b, q := f, una contraddizione designata e l'enunciato falso sul ponte no, quindi `explosive` fallisce (`contradiction_without_triviality`, Core `glut_without_explosion`); CONSISTENT: l'introduzione della disgiunzione vale e il sillogismo disgiuntivo fallisce (`lewis_route_blocked`, Core `disj_intro`, `disjunctive_syllogism_fails`); VALID: senza il valore b, nessun enunciato è designato insieme alla sua negazione (`classical_where_consistent`) | Berg Matthiasson 2020: "The standard response is to point to the possibility of paraconsistent logics that are well-behaved in this respect"; SEP Paraconsistent Logic: le tavole di LP (Sez. 3.6) e "paraconsistently, the inference of disjunctive syllogism is not generally valid"; Vanrie 2024: Wittgenstein esamina che cosa significhi la tesi di Turing invece di negare che i ponti crollerebbero | sì (verdetti informali pubblicati; controesempio LP come nella SEP); lavoro formale NUOVO | https://doi.org/10.1080/09608788.2020.1815646 ; https://biblio.ugent.be/publication/01HVGXYPB1HZ8YCVPVYA7DD3BJ/file/01J9V7856HK4JN53MJPK3F6ND2.pdf ; https://plato.stanford.edu/entries/logic-paraconsistent/ (Sez. 3.6) |
| A0083 (era K56) | Kripke, Wittgenstein on Rules and Private Language (1982), su PI 185 e 201 ("no course of action could be determined by a rule, because every course of action can be brought into accord with the rule"): quus, "x quus y = x + y, if x, y < 57; = 5 otherwise" (p. 9); "In the past I gave myself only a finite number of examples" (p. 8); "There can be no fact as to what I mean by 'plus'" (p. 21) | VALID: plus e quus concordano sotto 57 (`plus_quus_agree`) e differiscono su 68 + 57 (`plus_quus_differ`); VALID: ogni registro finito che si adatta a una funzione si adatta a due funzioni che differiscono al di là di esso (`finite_record_underdetermines`); VALID: `fidelity`, `reduction` e `uniqueness` danno "nessuna funzione è intesa" (`sceptical_conclusion`) | SEP (Wittgenstein, Sez. 3.5): la lettura scettica di Fogelin 1976 e Kripke 1982, "challenged" da Baker e Hacker, McGinn e altri; Kripke p. 11: una risposta deve dire "what fact ... constitutes my meaning plus, not quus"; formal-logos (Lean 4): il regresso dell'interpretazione di PI 198-201, una ricostruzione diversa | sì (verdetti informali pubblicati); lavoro formale NUOVO | Kripke, S. (1982), Wittgenstein on Rules and Private Language, Harvard University Press (nessuna copia online collegata: coperta da copyright) (pp. 8-21) ; https://plato.stanford.edu/entries/wittgenstein/ (Sez. 3.5) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Wittgenstein/InterpretationRegress/Solution.lean |
| A0084 (era K57) | Repliche considerate da Kripke: il significato come stato primitivo, "a state even more sui generis", che "seems desperate" (p. 51); la replica disposizionale, a cui si risponde con "not only my actual performance, but also the totality of my dispositions, is finite" (p. 26) | CONSISTENT: `fidelity`, `uniqueness`, plus inteso, quus che si adatta al registro e non inteso; `reduction` fallisce (`primitive_meaning_model`); CONSISTENT: riduzione a una disposizione totale con plus inteso (`dispositional_model`) | Kripke respinge entrambe le repliche (pp. 22-37, 51); il verdetto mostra soltanto che la conclusione scettica richiede la riduzione a una base FINITA | sì (consistente con la diagnosi di Kripke stesso); lavoro formale NUOVO | Kripke, S. (1982), Wittgenstein on Rules and Private Language, Harvard University Press (nessuna copia online collegata: coperta da copyright) (pp. 22-26, 51) |
| A0085 (era K58) | L'argomento del linguaggio privato (PI 243-315): "The words of this language are to refer to what only the speaker can know - to his immediate private sensations" (243); "I have no criterion of correctness. One would like to say: whatever is going to seem correct to me is correct. And that only means that here we can't talk about 'correct'" (258); "justification consists in appealing to an independent authority" (265); "to think one is following a rule is not to follow a rule" (202) | VALID: `needs_check` e `diary` non danno alcuna regola privata (`private_language_argument`, Core `Sufficient`); VALID: `distinction` e `whatever_seems` danno lo stesso (`pi202_no_private_rule`) | SEP Private Language, Sez. 3.3, la lettura Ortodossa come riassunta da Kenny: "where correction is impossible, talk of correctness is out of place"; gli autori della voce respingono questa lettura; formal-logos (Lean 4): un criterio di correttezza esatto esiste esattamente quando dati uguali non differiscono mai in correttezza, "not a formalization attributed to Wittgenstein" | sì (verdetto informale pubblicato sulla lettura Ortodossa); lavoro formale NUOVO | Wittgenstein, L. (1953), Philosophical Investigations, trans. G.E.M. Anscombe, Blackwell (PI 202, 243, 258, 265) ; https://plato.stanford.edu/entries/private-language/ (Sez. 3.2-3.4) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Logic/CorrectionCriterion.lean |
| A0086 (era K59) | La replica cartesiana: "while I may make mistakes about the external world, I can infallibly avoid error if I confine my judgments to my immediate sensations" (enunciazione della concezione cartesiana da parte della SEP, che cita Descartes, Principi I, 9); i critici "denied that truth demands corrigibility, or have sought to show that checking is possible in the private case too" (Kenny, citato dalla SEP) | CONSISTENT: una regola privata, nessun controllo indipendente, sembrare di seguire è seguire; `diary` e `whatever_seems` valgono, `needs_check` e `distinction` falliscono (`cartesian_model`); CONSISTENT: una regola privata con un controllo privato; `diary` fallisce (`private_check_model`) | SEP Sez. 3.3: le due strade dei critici; PI 265 risponde alla seconda ("As if someone were to buy several copies of today's morning paper") | sì (verdetti informali pubblicati); lavoro formale NUOVO | https://plato.stanford.edu/entries/private-language/ (Sez. 2, 3.3) ; Wittgenstein, L. (1953), Philosophical Investigations, trans. G.E.M. Anscombe, Blackwell (PI 265) |

Note sull'ambito:
- Embedding: un embedding superficiale della logica modale di ordine superiore nel Lean di base (mondi,
  accessibilità, proposizioni `W -> Prop`, un unico dominio costante di individui, quantificatori sugli
  individui e sulle proprietà). I quantificatori sulle proprietà spaziano su TUTTE le proprietà di Lean
  (semantica standard). L'embedding degli articoli è dichiarato fedele per i modelli i cui domini
  proposizionali sono quelli di un modello di Henkin (arXiv:2609.36279), una classe più ampia. Il modello
  di consistenza (G2)
  soddisfa gli assiomi anche su tutte le proprietà, e le dimostrazioni (G1, G3, G4) istanziano solo
  proprietà definibili da un lambda-termine (l'essere simile a Dio, NE, la negazione di una proprietà, la
  proprietà vuota, "essere tale che p").
- La condizione sul frame è un'ipotesi esplicita (`symm`, logica KB), mai incorporata.
- Sobel 1987 (On Being and Saying, MIT Press, pp. 241-261) non è stato ottenuto (solo una copia in
  prestito): la derivazione del collasso modale è letta nella sua forma successiva, Sobel 2004 (Logic
  and Theism, Cambridge UP, cap. IV sez. 6), che trascrive anche gli appunti di Goedel del 1970 e le
  note di Scott (appendici A e B). Il risultato 6 di ECAI 2014 cita Sobel 2004; IJCAI 2016, sez. 2,
  cita Sobel 1987.
- Il testo di Goedel del 1970 (Collected Works III, 1995, p. 403) enuncia la Definizione 2 senza il
  congiunto "phi(x)". La nota introduttiva di R. M. Adams (1995) osserva che così l'esistenza
  necessaria non è vera di nulla, e che un foglio precedente non datato (appendice B) definisce
  l'essenza con il congiunto. Questo è un difetto della definizione; che gli assiomi siano inconsistenti
  era rimasto, secondo l'articolo IJCAI 2016, "unnoticed until 2013", quando lo rilevò il dimostratore
  Leo-II.
- A0029 usa solo gli ingredienti che l'articolo IJCAI 2016 nomina (essenza di Goedel, NE, A1a, A2, A5);
  qualsiasi insieme più grande che li contenga (la lista completa di Goedel) è inconsistente a fortiori.
- Codifica di A0031: l'embedding di Blumson della logica libera negativa di O&Z: un individuo nullo per "non
  denota nulla", quantificatori liberi sugli altri, `atomic` un predicato di predicati, i tre assiomi
  logici (negatività, identità atomica, schema delle descrizioni di Russell per i predicati atomici)
  raccolti in `FreeDescLogic` e presi come ipotesi esplicita. Quali predicati siano atomici è una
  premessa di ciascun teorema, mai incorporata.
- Divergenza su A0031: O&Z 2011 enunciano l'argomento semplificato con la Premessa 2 come sua unica premessa
  non logica. Nel loro input per Prover9 ogni predicato non logico è atomico per costruzione (Blumson,
  Sez. 7), quindi l'atomicità di "maggiore di" vi è una premessa nascosta; Blumson la rende esplicita e
  Nitpick confuta l'argomento senza di essa; il nostro controesempio (due individui, "maggiore di" vero di
  tutto compreso l'individuo nullo) mostra lo stesso. Tutti e tre concordano una volta nominata la
  premessa. Lo stesso controesempio mostra che la versione del 1991 richiede la Premessa 1.
- A0031 Rushby: PVS ha termini totali e una descrizione definita `the(greatest)` con un obbligo di typecheck
  (singoletto); noi enunciamo "il più grande" come testimone unico. La sua sostituzione della Premessa 2
  (`someone` + `reality_trumps`) implica la Premessa 2 di O&Z (la sua Sez. 4).
- A0032: "la replica standard" è codificata come premessa (`NoMaximum`), non come un fatto sulle isole. Per
  la forma semplificata la replica richiede anche che "esiste nella realtà" sia atomico: senza di ciò un
  modello soddisfa la Premessa 2 perché la descrizione non denota nulla ed "esiste" è vero dell'individuo
  nullo. Siegwart 2014 e Garbacz 2012 (citati dalla SEP e da Rushby/Blumson) non sono stati letti
  direttamente.
- A0033-A0035, formalizzazioni precedenti (ricerca del 2026-12-07): ricerche web di formalizzazioni delle Cinque
  vie, della Prima via e della Tertia via in Isabelle, Coq, Lean, PVS e Prover9, e la sezione
  "Logic/Philosophical aspects" dell'Archive of Formal Proofs. Trovati: Ramos, Hulak, de Queiroz, "Foundations
  and Limits of Essentially Ordered Causal Regress Arguments", Archive of Formal Proofs, agosto 2026
  (Isabelle/HOL, la SECONDA via; la Prima e la Terza via sono dichiarate fuori dal suo ambito); Salamucha
  1934, "The proof ex motu for the existence of God", un'analisi logica carta e penna della Prima via, non
  verificata a macchina e qui non letta. Non è stata trovata alcuna Prima o Terza via verificata a
  macchina, da cui "lavoro nuovo".
- Codifica di A0033: "nessun regresso all'infinito" è la buona fondatezza di "y muove x" (ogni collezione non
  vuota ha un membro che nulla in essa muove). Ciò esclude anche i cicli, quindi implica "mosso da altro";
  una lettura più debole (nessuna catena infinita di motori DISTINTI) lascerebbe spazio ai cicli e darebbe
  a "mosso da altro" un ruolo. La giustificazione di Tommaso della premessa sul regresso (i motori
  secondi muovono solo in quanto mossi dal primo) non è formalizzata: la premessa è presa come data.
- Codifica di A0034: "possibile non essere" è letto con la glossa di Tommaso stesso, "in qualche tempo non
  è"; la lettura modale (qualche mondo possibile) discussa da Rowe e Plantinga ha la stessa forma di
  scambio di quantificatori e non è formalizzata separatamente. "Le cose contingenti hanno un inizio"
  (`began`) legge "si trovano generate e corrotte". Le premesse di riparazione sono una lettura tra
  quelle presenti in letteratura, non una tesi sull'intenzione di Tommaso.
- A0035: Hume scrive contro l'argomento alla Clarke di Demea, non contro Tommaso per nome; l'associazione di
  ciascun punto a una premessa di A0033/A0034 è nostra. Ogni punto è un modello: mostra che la logica da sola
  non impone la premessa contestata, non che la premessa sia falsa.
- Codifica di A0036: una massima è una tripla (circostanze, atto, scopo) su agenti e mondi, come nella
  Definizione 1 di Singh; "autodistruttiva" è il "non universalizzabile" di Singh senza la condizione di
  buona formazione della Definizione 5 di Singh. Quella condizione protegge proprio la direzione "non
  universalizzabile, dunque vietata", e Singh spiega che toglierla rende inconsistente il suo sistema. Lean
  invece assume la direzione senza condizione per massime arbitrarie, come premessa `FUL` del teorema; le
  premesse risultano consistenti in un modello (`ful_model_lying_vs_honest`), ma la calibrazione rispetto a
  Singh vale solo per l'esito, non per la derivazione. "La fiducia crolla"
  (`trust_collapses`) è il passo intermedio di Kant stesso (4:422), preso come premessa e non derivato da ciò
  che una promessa è. "Vietato" è un primitivo e la Formula della legge universale una
  premessa su di esso, mai incorporata. Nessuna logica deontica: i connettivi diadici della logica di base
  di Singh non sono riprodotti. La lettura della contraddizione nel concetto (nel mondo universalizzato
  non vi sarebbero promesse: SEP, Kant's Moral Philosophy, Sez. 5) non è formalizzata.
- A0036, altre formalizzazioni trovate (non usate come calibrazione): T. Olson, "Formalizing Kantian Ethics:
  Formula of the Universal Law Logic (FULL)", arXiv:2604.14254 (aprile 2026), una logica modale
  quantificata con una derivazione carta e penna del fatto che la falsa promessa è impermissibile, da
  premesse della stessa forma delle nostre (nessun assistente di dimostrazione menzionato); Kroy 1976 e
  Stephenson, Sergot, Evans 2019, citati da Singh e trovati tramite ricerca, non letti.
- Codifica di A0037: i doveri sono letti come condizioni sull'unica risposta data, in un caso in cui una
  risposta non può essere evitata (Kant 8:426). I modelli mostrano a quale premessa rinuncia ciascuna
  posizione; non mostrano che la premessa sia falsa. Korsgaard 1986 (citato da Singh) non è stato letto
  direttamente.
- A0038: il modello ha due agenti e quattro mondi; la fiducia nelle promesse viene meno solo dove la falsa
  promessa è generale. Kitcher 2003 e Wood 1999 non sono stati letti direttamente.
- A0039-A0040, formalizzazioni precedenti (ricerca del 2026-12-07): ricerca su arXiv (Descartes, ontological;
  existence, predicate, Kant), la sezione "Logic/Philosophical aspects" dell'Archive of Formal Proofs (16
  voci: Goedel, Scott, Fitting, Anderson, Lowe, Anselm, Gewirth, la Seconda via, nessuna su Descartes o
  sull'obiezione di Kant), OpenAlex. Trovati solo lavori carta e penna, noti dagli abstract e non letti:
  R. S. Silvestre, "A Brief Critical Introduction to the Ontological Argument and its Formalization:
  Anselm, Gaunilo, Descartes, Leibniz and Kant", e G. Mion, "On Kant's Hidden Ambivalence Toward
  Existential Generalization in his Critique of the Ontological Argument", entrambi nel numero speciale
  del 2018 "Formal Approaches to the Ontological Argument" del Journal of Applied Logics. A quella
  data non è stata trovata alcuna versione verificata a macchina della Meditazione V o dell'obiezione di
  Kant, da cui "lavoro nuovo".
- A0039-A0040, aggiunta del 2026-12-22 (letti due repository di GitHub, Lean 4, non compilati qui).
  rravvenu-bot/Lean-PHI, `LeanPhi/Descartes/Essence.lean` (https://github.com/rravvenu-bot/Lean-PHI,
  17 dicembre 2026): "se c'è un'istanza da qualche parte, ce n'è una ovunque" non dà un'istanza
  (`thoughtContrast`), lo stesso verdetto di `kant_unconditional_invalid`; l'esistenza segue se ciò che
  appartiene alla natura è vero della cosa (`assertsExistence`).
  superpeterlinkai-png/formalization-of-philosophical-arguments-public
  (https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public),
  `corpus/chapters/Descartes.lean` (20 dicembre 2026): `necessaryExistence` è valido con una premessa
  separata, che ciò che ha l'esistenza nella propria essenza ci sia, e `withoutExistentialForce` è un
  controesempio senza di essa. Entrambi concordano con A0039, dove quel passo sta dentro `SupremelyPerfect`
  (nota seguente). Il secondo repository ha anche, su A592-599, lo stesso concetto con e senza un'istanza
  (`existenceBeyondMarks` in `corpus/PhilosophyLean/KantCritiques.lean`, 15 dicembre 2026), un enunciato
  diverso da quelli di A0040.
- Codifica di A0039/A0040: l'unica differenza è il dominio del quantificatore. In A0039 spazia sugli oggetti
  del pensiero e l'esistenza è un predicato `E`; in A0040 le cose di un mondo sono le cose che vi esistono
  (un tipo `D w` per mondo) e "esistenza necessaria" può essere letta solo come proprietà del concetto,
  istanziazione in ogni mondo. In A0039 il passo da "appartiene all'idea" a "è vero della cosa" è una
  premessa che sta nella definizione `SupremelyPerfect` (ogni perfezione è vera di x); Descartes la enuncia,
  Lean non la dimostra. La replica di Descartes stesso alla lettura "condizionale" (il monte e la
  valle, Meditazione V) è riportata nella pagina, non formalizzata.
- A0041-A0042, formalizzazioni precedenti (ricerca del 2026-12-07): OpenAlex ("Spinoza Ethics" con automated
  theorem prover, Prover9, formalization, Isabelle, proof assistant), arXiv, la ricerca di repository di
  GitHub ("spinoza ethics"), Crossref per Jarrett. Trovati: C. Jarrett, "The logical structure of
  Spinoza's Ethics, Part I", Synthese 37 (1978) 15-65, doi:10.1007/BF00869440 (confermato; non ad
  accesso aperto, non letto; recensito da J. Bennett e P. van Inwagen, Journal of Symbolic Logic 49
  (1984)); il repository github.com/skbaek/Ethics (2015), una verifica in Coq di P1-P11 "using Charles
  Jarrett's formalization", in una logica bimodale, con "Axioms 8-13, 18 ... suppressed premises from
  Jarrett's formalization", tra cui `M (exists x, Gd x)` (possibilmente un Dio esiste), usata dalla sua
  dimostrazione di P11; J. K. Horner, "A Computationally Assisted Reconstruction of an Ontological
  Argument in Spinoza's The Ethics", Open Philosophy 2 (2019), doi:10.1515/opphil-2019-0012 (Prover9;
  noto dall'abstract: "Dio esiste" non può essere derivato dalle definizioni e dagli assiomi della Parte
  I, ed è derivato dopo l'aggiunta di assunzioni ausiliarie); Y. Nakamura, "Bennett's Conjecture in Lean
  4", arXiv:2605.02331 (maggio 2026; letto: P5 nella sua forma "tutti gli attributi" deriva da un assioma
  PSR, la forma "un qualsiasi attributo" no, controesempio a quattro elementi; un risultato analogo per un
  assioma di P14); github.com/pauljv07/Ethics-spinoza-in-lean (Lean 4, agosto 2026; README letto: "P11
  God exists: + PSR + conceivability of God", P7 "+ PSR"); M. Janowicz et al., "Application of Automated
  Theorem-Proving to Philosophical Thought: Spinoza's Ethics" (2017, doi:10.1007/978-981-10-4154-9_59,
  non letto); J. Strzelecki 2021 (modello in Prolog, non letto). La nostra codifica è stata scritta a
  partire dal testo, non da nessuno di questi; i suoi risultati concordano con essi dove si sovrappongono
  (P7 e P11 richiedono una premessa PSR e una premessa di concepibilità o di possibilità; P5 richiede più
  di quanto Spinoza enunci).
- Codifica di A0041: il dominio è costituito dalle cose che possono essere concepite (come in A0039),
  l'esistenza un predicato ai mondi; Def. 1 "l'essenza implica l'esistenza" è "esiste in ogni mondo", il
  che rende Ass. 7 una conseguenza; il passo da "la sua natura è concepibile solo come esistente" a
  "esiste" è dunque una premessa che sta nella definizione, non qualcosa che Lean dimostra. "Attributi
  infiniti" (Def. 6) è letto "ogni attributo", come nella dimostrazione di P14. Def. 3 è usata solo come
  "una sostanza è concepita per nient'altro che per sé"; Ass. 4 come "un effetto è concepito per mezzo della
  sua causa". Il corollario di P6 è dimostrato nella seconda forma, breve, di Spinoza (Ass. 4 e Def. 3), non
  tramite P2, P3 e P5. Il passo da P4 e P1 a `by_attributes` (messi da parte i modi) è preso come premessa,
  non derivato.
- A0042: l'obiezione di Bayle (Dictionnaire, "Spinoza", nota N: l'estensione, un attributo non realmente
  distinto dalla sua sostanza, ha parti esterne le une alle altre, quindi ogni parte sarebbe una
  sostanza) attacca l'unità della sostanza da un altro lato, la divisibilità dell'estensione; è riportata
  nella pagina, non formalizzata. Garrett 1990 e Della Rocca 2008 (repliche all'obiezione) sono noti
  tramite Nakamura 2026 e la SEP, non letti.
- A0043-A0046, formalizzazioni precedenti (ricerca del 2026-12-07): arXiv (abstract: "problem of evil", "free
  will defense", "free will defence", "best of all possible worlds", theodicy, "transworld depravity"),
  OpenAlex (problem of evil con automated theorem prover, Isabelle, proof assistant, Prover9; free will
  defense formalization; Leibniz best possible world formalization; transworld depravity formal), la
  ricerca di repository di GitHub (problem of evil con Lean, Isabelle, Coq; "free will defense"; "logical
  problem of evil"; theodicy formal), la sezione "Logic/Philosophical aspects" dell'Archive of Formal
  Proofs (16 voci, nessuna sul male o sul migliore dei mondi possibili), PhilArchive (bloccato all'accesso
  automatico; i suoi record trovati tramite OpenAlex). Trovati solo lavori formali carta e penna: G. B. da
  Silva e F. M. Bertato, "Formal Theodicy: Religious Determinism and the Logical Problem of Evil",
  Edukacja Filozoficzna (2021), doi:10.14394/edufil.2020.0018, un sistema modale del primo ordine N3 sulla
  scia dei due sistemi di E. Nieznanski (abstract letto); gli stessi autori, "Can God be All-Good,
  All-Knowing, and All-Controlling? A New Solution to the Logical Problem of Evil", Logica Universalis
  (2026), doi:10.1007/s11787-026-00415-8, una teoria del primo ordine con un modello insiemistico
  (abstract letto); F. M. Bertato e I. M. L. D'Ottaviano, "The Logical Problem of Evil from a
  Paraconsistent Perspective", TheoLogica (2026), doi:10.14428/4qr69138 (letto: un sistema classico del
  primo ordine con un risultato di consistenza dimostrato a mano, poi un'alternativa paraconsistente); Y.
  Dag, "Revisiting the Logical Problem of Evil via Modal Tension", PhilArchive DARTLZ (un argomento
  modale contro la difesa del libero arbitrio a partire dall'immutabilità e dal principio di ragion
  sufficiente; abstract letto). Nessuno è verificato a macchina; la nostra codifica è stata scritta a
  partire dai testi.
- Codifica di A0043: i mondi sono completi ("the whole succession and the whole agglomeration of all
  existent things", Teodicea 8); "migliore" significa "nessun mondo è migliore", non "migliore di ogni
  altro mondo", quindi pareggi e mondi incomparabili sono ammessi dalla definizione ed esclusi dalle
  premesse (`leibniz_best_unique`). Gli attributi sono proposizioni il cui contenuto è solo ciò che dice
  `creates_best` (o `not_worse`); la distinzione di Leibniz tra necessità morale e metafisica (Dio "can do
  everything, He wills to do the best", nota di Latta a Monadologia 53) non è formalizzata. Adams 1972
  ("Must God Create the Best?") è noto tramite la SEP, non letto.
- Codifica di A0044: le premesse di Mackie sono lette sui mondi ("elimina il male per quanto può" = se Dio
  può creare un mondo senza male, il mondo che Dio crea non ne ha). In questa lettura la derivazione
  richiede una terza premessa aggiuntiva, che un mondo senza male sia possibile; Mackie la asserisce (p.
  209) per creature libere che scelgono sempre il bene. L'onniscienza non è tra le tre proposizioni di
  Mackie e non è necessaria. Il paradosso dell'onnipotenza (pp. 210-212) è riportato nella pagina, non
  formalizzato.
- Codifica di A0045: il modello segue il metodo di Plantinga stesso (un possibile stato di cose in cui le
  proposizioni sono vere, pp. 24-26) e il suo scenario (35)-(36); i controfattuali della libertà che
  rendono impossibile per Dio creare il mondo santo sono codificati come un fatto del modello
  (`pNeedsCausingChoices`), non derivati. Il male naturale (Plantinga, parte I, sezione 10, da p. 57)
  non è formalizzato. Il modello mostra consistenza, non verità: Mackie (1982) e la IEP discutono se la
  consistenza sia l'intero problema.
- Codifica di A0046: "meno male" e "gli stessi altri beni" sono relazioni primitive; non si assume alcuna
  misura del valore. L'argomento evidenziale (Rowe 1979, "The Problem of Evil and Some Varieties of
  Atheism"; SEP Sez. 3) conclude che l'esistenza di Dio è improbabile, non impossibile: non è né VALID né
  INVALID nel senso qui usato, quindi questo repository non gli dà alcun verdetto. La domanda di Voltaire
  "Set you this limit to the power supreme?" (Lisbona) colpisce la stessa premessa del "nessun limite" di
  Mackie (A0044, A0045).
- A0047-A0052, formalizzazioni precedenti (ricerca del 2026-12-07): l'API di arXiv (tutti i campi o
  abstract: "pascal's wager", "pascal wager", "design argument" con God, "teleological argument",
  "argument from design", Paley con watch), OpenAlex (Pascal's wager con formalization, proof assistant,
  Isabelle, automated theorem; design argument con formalization, Isabelle, proof assistant;
  teleological argument con automated theorem prover; Paley watchmaker formal logic), la ricerca di
  repository di GitHub (pascal wager con lean, isabelle, coq: nessuno; "pascals-wager" e "pascal wager":
  pagine web, giochi e saggi, nessuna dimostrazione; teleological argument, paley design argument:
  nessuno; watchmaker argument: una simulazione in Matlab di orologi che evolvono), e la sezione
  "Logic/Philosophical aspects" dell'Archive of Formal Proofs (16 voci, nessuna sul disegno o sulla
  scommessa). Trovato, non verificato a macchina: E. K. Chen e D. Rubio, "Surreal Decisions", Philosophy
  and Phenomenological Research 100 (2020) 54-74, arXiv:2111.00862 (abstract letto: con utilità e
  probabilità surreali "the pure Pascalian strategy beats all mixed strategies"). La nostra codifica è
  stata scritta a partire dai testi.
- Codifica di A0047: `Adapted` e `HasDesigner` sono predicati primitivi; le otto repliche di Paley del cap.
  1 (l'orologio che funziona male, parti di uso sconosciuto, "a principle of order", "the laws of
  metallic nature") sono riportate nella pagina. Il cap. 2 (un orologio che produce un altro orologio:
  "contrivance must have had a contriver" per quanto lunga sia la serie) ha la forma di A0033 e non è
  formalizzato separatamente.
- Codifica di A0048: "spiega" e "spiega meglio" sono primitivi; non si assume alcuna misura della virtù
  esplicativa (SEP, Sez. 2.3: "the assessment of 'best' is ... notoriously tricky"). La regola di
  inferenza è una premessa in due letture ("se" per `paley_ibe_valid`, "solo se" per
  `darwin_undercuts_ibe`). Le letture di verosimiglianza e bayesiana (SEP, Sez. 2.3.1) danno
  probabilità, non verdetti nel senso qui usato, e non sono formalizzate. Le ipotesi rivali di Filone (il
  mondo come un animale o un vegetale, Parti VI-VII; l'ipotesi epicurea, Parte VIII) sono candidati
  precedenti dello stesso tipo e sono riportate nella pagina.
- Codifica di A0049: i progettisti sono cose dello stesso tipo delle loro opere, quindi la premessa
  universale di A0047 può applicarsi a loro; `mind_adapted` è la premessa che lo fa. Se una mente mostri
  "adattamento delle parti a un fine" nel senso di Paley è esattamente ciò che il difensore può negare.
- Codifica di A0050: i valori sono interi o `inf` (conta solo la finitezza); le probabilità sono pesi
  naturali, e ogni valore atteso è moltiplicato per lo stesso peso totale positivo, il che lascia
  invariati tutti i confronti; 0 per infinito fa 0. "Massima utilità attesa (quando ce n'è una)" è letto
  come massimo STRETTO. L'obiezione che la credenza non dipende dalla volontà (SEP, Sez. 7: Pascal
  risponde "by acting as if they believed, taking the holy water") riguarda che cosa sia l'atto di
  scommettere, non l'inferenza, ed è riportata nella pagina, non formalizzata. Gli argomenti della
  superdominanza e dell'aspettativa che precedono la scommessa nel testo (SEP, Sez. 2-3) non sono
  formalizzati.
- Codifica di A0051: le puntate sono esclusive per costruzione (un atto è una puntata). Schlesinger
  1994, Jordan 1994 e Lycan e Schlesinger 1989 sono noti tramite la SEP, non letti.
- Codifica di A0052: un dispositivo aleatorio con D esiti equiprobabili; il verdetto dipende
  dall'aritmetica, in cui l'infinito assorbe ogni multiplo positivo (`XVal.scale_pos_inf`): con utilità
  surreali (Chen e Rubio 2020) la strategia pura batte quelle miste. Duff 1986 e Jeffrey 1983 (citati da
  Hajek) non sono stati letti; l'estensione di Hajek a ogni atto ("isn't anything that an agent might
  choose to do really a mixed strategy") e la replica di Monton del 2011 sono riportate nella pagina, non
  formalizzate.
- A0053-A0056, formalizzazioni precedenti (ricerca del 2026-12-07): l'API di arXiv (tutti i campi: cogito,
  11 risultati; "cogito ergo sum", 2; paralogism, 49, tutti in biologia o informatica; Descartes con
  "free logic", 0; Lichtenberg con thinks, 0; "existential inconsistency", 0), la ricerca di repository
  di GitHub (cogito con linguaggio Lean, Isabelle o Coq: 0; "paralogism kant": 0; "cogito descartes": 7,
  pagine web, giochi e programmi, nessuna dimostrazione), l'Archive of Formal Proofs (pagina delle sezioni
  e ricerca nel sito: nessuna voce su Descartes, il cogito o i paralogismi) e OpenAlex (cogito con
  formalization, con free logic, con proof assistant; first paralogism con substance). Trovati, non
  verificati a macchina e non letti: "From middle to minor: ambiguity and validity in Kant's
  Paralogisms" (2018), "Kant's First Paralogism" (Philosophical Review 2010,
  doi:10.1215/00318108-2010-011), "Hintikka on Descartes's Cogito" (2009, doi:10.33112/nm.4.1.6). La
  nostra codifica è stata scritta a partire dai testi.
- A0053-A0056, aggiunta del 2026-12-22 (letti tre repository di GitHub, Lean 4, non compilati qui):
  moritzbrantner/formal-logos, `TruthCore/Logic/CogitoSubject.lean`
  (https://github.com/moritzbrantner/formal-logos, nel repository dal 27 ottobre 2026, sfuggito alla
  ricerca precedente): da "si verifica un pensiero" segue "qualche soggetto ha un pensiero" con la
  premessa che ogni pensiero che si verifica abbia un soggetto, e non senza di essa. Gli enunciati sono
  stati confrontati con A0054: gli stessi due verdetti. Il suo modello con due portatori di UN pensiero è un
  enunciato diverso da `lichtenberg_no_single_subject` (nessun soggetto unico di TUTTI i pensieri); il file
  non indica né Descartes né Lichtenberg come fonte di una tesi. rravvenu-bot/Lean-PHI,
  `LeanPhi/Descartes/Cogito.lean` (https://github.com/rravvenu-bot/Lean-PHI, 17 dicembre 2026), e
  superpeterlinkai-png/formalization-of-philosophical-arguments-public
  (https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public),
  `thinkingNow` in `corpus/chapters/Descartes.lean` (20 dicembre 2026) e `paralogism` in
  `corpus/PhilosophyLean/KantCritiques.lean` (15 dicembre 2026), trattano la Meditazione II e il paralogismo
  di Kant con altri enunciati; non si afferma alcun accordo con A0053, A0055 o A0056.
- Codifica di A0053: la logica libera è quella di `Proofs/Core/Descriptions.lean` (un individuo nullo per
  "non denota nulla", il quantificatore libero `FEx`). Il controesempio fa valere "pensa" dell'individuo
  nullo: si tratta di una logica libera POSITIVA, la lettura dell'esempio di Amleto di Hintikka. Nella
  logica libera NEGATIVA del Core (predicati atomici falsi di ciò che non denota) il cogito è valido non
  appena "pensa" è atomico, quindi Principi I.10 può essere letto o come premessa o come la scelta di una
  logica libera negativa con "pensa" atomico. La definizione di inconsistenza esistenziale di Hintikka
  stesso, "p e a esiste" inconsistente, è formalizzata in A0056, non qui.
- Codifica di A0054: pensieri e soggetti sono due tipi; "si verifica un pensare" significa che il tipo dei
  pensieri è abitato. L'aforisma è letto nell'edizione del 1800 (Vermischte Schriften, vol. 2, p. 96); il
  suo numero nel quaderno K (K 76 nelle edizioni moderne) non è stato controllato su quelle edizioni. Che
  l'appunto neghi il passo a un pensante è la lettura della SEP ("Descartes' Epistemology", Sez. 4.1),
  secondo cui Russell (1945) lo riecheggia. Il passo a UN soggetto di tutti i pensieri non è
  nell'appunto; il testo per esso è Russell 1912, cap. 2 (letto il 2026-12-24), che concede che un vedere
  comporti qualcosa che vede; la forma di scambio di quantificatori è nostra.
- Codifica di A0055: i due sensi sono due predicati (`RealSubject`, `LogicalSubject`), come in
  `Proofs/Core/Equivocation.lean`; "non può essere pensato altrimenti che come soggetto" è primitivo in
  ciascun senso. Il testo letto è la seconda edizione (B410-411, traduzione di Meiklejohn); la versione
  della prima edizione (A348-351) non è stata letta direttamente. Gli altri tre paralogismi (semplicità,
  personalità, idealità) non sono formalizzati.
- Codifica di A0056: contesti di proferimento con un parlante e un predicato di esistenza `E` (qui
  l'esistenza è un predicato, come in A0039); `utterer_exists` è una premessa, non un teorema: è ciò che la
  Meditazione II asserisce e ciò che Hintikka chiama la performance. L'ulteriore tesi di Hintikka secondo
  cui il cogito è una performance piuttosto che un'inferenza è un'interpretazione di Descartes e non è
  qualcosa che un verdetto possa decidere; la formalizzazione mostra soltanto che entrambe le letture
  hanno la forma enunciata.
- A0057-A0061, formalizzazioni precedenti (ricerca del 2026-12-07): l'API di arXiv (tutti i campi: hegel, 27
  risultati; nietzsche, 10; "eternal recurrence", 5; "empty formalism", 1; perspectivism, 83; "genetic
  fallacy", 0; dialetheism, 2; "logic of paradox", 13: nessuno una formalizzazione di questi argomenti;
  due articoli collegano il ritorno a cosmologie cicliche), la ricerca di repository di GitHub (nietzsche
  con linguaggio Lean: 2, uno pertinente; hegel con linguaggio Lean: 3, tutte librerie software di nome
  Hegel; nietzsche con linguaggio Isabelle, hegel con linguaggio Coq, "empty formalism", perspectivism con
  nietzsche: 0; "eternal recurrence": 13, giochi e testi; paraconsistent con linguaggio Lean: 4, nessuno
  su LP e Hegel) e OpenAlex (empty formalism con Hegel e Kant; genetic fallacy con Nietzsche e genealogy;
  Priest dialectic e dialetheic). Trovato e letto: D. Arrowood, "nietzsche-lean-eternal-return" (Lean
  4.34.1 con Mathlib; commit del 5-6 dicembre 2026; letti il README e `NietzscheLean/EternalReturn.lean`):
  periodicità definitiva su un tipo finito, periodicità con una legge biiettiva, e i controesempi
  `Nat.succ` e la mappa costante su Bool. A0059 concorda su entrambi i verdetti; la codifica qui è stata
  scritta indipendentemente e dimostra il passo della piccionaia nel Lean di base.
- Avvertenza interpretativa, A0057-A0061: le tesi formalizzate sono quelle che la letteratura secondaria
  citata ricostruisce essa stessa come argomenti. Altre letture: per A0057, le repliche kantiane (la replica
  secondo cui l'agente che usa un'istituzione la accetta già, Freyenhagen 2011, Sez. II; le letture della
  contraddizione logica e pratica, sua nota 26, che cita Korsgaard 1996); per A0058, le letture secondo cui
  le contraddizioni di Hegel non sono contraddizioni logiche (Wandschneider 2010, Inoue 2014, Duesing
  2010, come riportato nella SEP "Hegel's Dialectics", Sez. 4) e d'Agostini 2021 (SEP "Dialetheism", Sez.
  2.1); per A0059, la lettura pratica di La gaia scienza 341 a partire da Nehamas 1985 (SEP "Friedrich
  Nietzsche", Sez. 6.3); per A0060, Geuss 1994 e Srinivasan 2019, secondo cui la Genealogia non argomenta
  dall'origine all'invalidità; per A0061, Clark 1990 (Nietzsche abbandonò la negazione della verità), Hales
  e Welshon 2000 (alcune tesi ricadono fuori dalla tesi), Nehamas (il prospettivismo come "any view might
  be false").
- Codifica di A0057: il vocabolario di A0036 (massima, contraddizione pratica, `FUL`) è riusato invariato; in
  ogni modello `prohibited` è "autodistruttiva", la relazione minima che soddisfa `FUL`. I modelli non
  dicono che il furto sia sbagliato o giusto; dicono che il test da solo non lo decide. È formalizzata
  solo la terza tesi di Freyenhagen (falsi positivi) e la sua riparazione; le sue prime due tesi (nessuna
  dottrina immanente dei doveri, nessun criterio) non sono enunciati che un verdetto possa controllare. La
  traduzione letta è quella di Dyde (1896); il testo di Hegel stesso non è stato confrontato.
- Codifica di A0058: LP con valori t, b, f, designati t e b, negazione che scambia t e f, congiunzione il
  minimo; è codificato solo il frammento proposizionale necessario per l'esplosione (nessun condizionale,
  quindi il fallimento del modus ponens in LP non è mostrato). Priest 1989 non è stato letto
  direttamente; la sua posizione è riportata dalla SEP "Hegel's Dialectics", Sez. 4.
- Codifica di A0059: "un numero finito di stati" è un codice iniettivo in {0, ..., n - 1}; il tempo è dato
  dai numeri naturali e la legge da una funzione, quindi tempo infinito e determinismo sono incorporati in
  `orbit`. Il tempo comincia da 0, quindi `recurrence_forever` mostra solo la ripetizione FUTURA, non
  l'"has already repeated itself an infinite number of times" dell'appunto. Che lo stato presente ritorni
  (`present_need_not_return`) si può riparare con una legge reversibile o con un passato infinito, che
  Nietzsche enuncia (WP 1066: l'universo "never began to develop"); nessuno dei due è formalizzato qui, il
  secondo lo è in MARKUS-LEARNING/eternal-recurrence (https://github.com/MARKUS-LEARNING/eternal-recurrence,
  Lean 4 con Mathlib, primo commit del 12 dicembre 2026, `loop_of_finite_range`; letto il 2026-12-22, non
  compilato qui). Le ruote di Simmel sono osservate ai giri completi della prima ruota; la posizione della terza
  ruota dopo k giri è rappresentata dall'indice k, che codifica, senza dimostrarlo, che k / pi non è mai
  un numero intero. La seconda obiezione di Simmel (che un ritorno identico sotto ogni aspetto non
  aggiunge nulla eticamente) non è formalizzata. Il testo di WP 1066 è un appunto, non un argomento
  pubblicato; Kaufmann: "it is only in his notes that we encounter these attempts".
- Codifica di A0060: `from_M`, `valid`, `harmful`, `tracks`, `justified` sono predicati primitivi dei
  valori. Leiter (2002) è letto attraverso la citazione in Metzger (2010, p. 15); Kail (2011) e Geuss
  (1994) attraverso Srinivasan (2019, Sez. 5); nessuno dei tre è stato letto direttamente. Srinivasan è
  stato letto il 2026-12-24 nel manoscritto accettato del deposito di Oxford; i numeri delle sezioni sono
  i suoi, e le pagine pubblicate non sono state confrontate. Nessun testo letto qui dice che la Genealogia
  inferisca l'invalidità dall'origine: Srinivasan enuncia la fallacia a proposito di Senofane, e Nietzsche
  attribuisce il passo agli storici della morale che critica.
- Codifica di A0061: la lettura forte usa un predicato di verità non qualificato; la lettura più debole una
  relazione "vero dalla prospettiva q". Per la tesi più debole non si assume alcuno schema di verità: è
  consistente che essa valga di ogni tesi, compresa se stessa, pur essendo vera da una sola prospettiva.
  Hales e Welshon (2000) e Danto (1965) non sono stati letti direttamente; la domanda di Danto è citata
  da Clark (1990, p. 151).
- A0062-A0065, formalizzazioni precedenti (ricerca del 2026-12-07): la ricerca di repository di GitHub
  ("russell paradox": 6, un file Agda sul paradosso di Russell nella teoria dei tipi; "russell paradox"
  con linguaggio Lean, Coq o Isabelle: 0; "basic law V": 25, nessuno pertinente; "frege way out": 0;
  frege con linguaggio Lean: 4, uno sul frammento proposizionale della Begriffsschrift, nessuno sulla
  Legge fondamentale V; "intuitionistic logic" con linguaggio Lean: 7; "kripke intuitionistic": 6;
  "excluded middle" con linguaggio Lean: 3), la ricerca di codice di GitHub ("russell paradox" in file
  Lean: 87; in file Isabelle: 9, tra cui TAO_99_Paradox.thy della voce AFP PLM, non letto; i nomi
  rimandano alla teoria degli insiemi o alla teoria degli oggetti, non alla legge di Frege), l'API di
  arXiv (tutti i campi: "basic law V", 6, sui principi di astrazione e la loro forza, nessuno una
  derivazione verificata a macchina; "Frege's way out", 0; "russell's paradox" con formalization, 10,
  nessuno una formalizzazione della legge di Frege; "excluded middle" con lean, 4, nessuno su questa
  questione). Trovati e letti: Mathlib `Function.cantor_injective` e `cantor_surjective`
  (Mathlib/Logic/Function/Basic.lean); Metamath set.mm `ru` (https://us.metamath.org/mpeuni/ru.html); il
  file del corso Logical Verification LoVe12_Russell.lean (il paradosso di Russell in una teoria dei tipi
  senza universi, sulla scia di Coquand); B. Bentzen, D. Chen, H. Guo, "ipl" (Lean 3 con mathlib,
  https://github.com/bbentzen/ipl, file src/completeness/nolem.lean: due mondi, l'atomo vero solo in
  quello superiore, lemma `no_lem`). Non è stata trovata alcuna formalizzazione verificata a macchina del
  V' di Frege.
- Codifica di A0062: un concetto è un predicato di Lean sul tipo degli oggetti, quindi la comprensione è
  incorporata; `ext` è una qualsiasi funzione dai concetti agli oggetti. Va e Vb sono le due direzioni
  della Legge fondamentale V; in ogni derivazione è usata solo Vb. La Legge V di Frege stesso riguarda i
  decorsi di valori delle funzioni, di cui le estensioni dei concetti sono un caso speciale (SEP "Frege's
  Theorem", Sez. 2.4); è codificato solo il caso speciale. L'edizione di van Heijenoort della lettera di
  Russell non è stata letta direttamente; la lettera è citata dalla SEP "Russell's Paradox", Sez. 2.4.
- Codifica di A0063: la lettura tipata pone le estensioni nel tipo `A -> Prop`, con l'estensione di F che è
  F stesso; la teoria dei tipi di Russell (ramificata, con riducibilità) non è codificata. V' è
  codificato come stampato nel supplemento della SEP. Il risultato pubblicato copre ogni dominio con più
  di un oggetto; A0063 lo dimostra per due oggetti e per ogni dominio con una mappa iniettiva che sposta
  ogni oggetto (ogni dominio finito con due o più oggetti ne ha una, un ciclo; così ogni dominio infinito,
  con un argomento di scelta), non per un dominio arbitrario con due oggetti distinti. Quine 1955, Geach
  1956 e Cook 2019 non sono stati letti direttamente; i loro risultati sono riportati dal supplemento
  della SEP. Il Principio di Hume e il Teorema di Frege (la riparazione neologicista) non sono
  formalizzati.
- Codifica di A0064-A0065: due livelli. In Lean stesso, un teorema usa il terzo escluso quando
  `#print axioms` elenca `Classical.choice` (`Classical.em` ne è derivato). Lean non può enunciare che
  qualcosa non è dimostrabile in Lean, quindi la non derivabilità è mostrata per un piccolo calcolo
  oggetto: formule proposizionali, deduzione naturale con (NK) e senza (NJ) la regola del terzo escluso,
  e correttezza rispetto a una catena di Heyting a tre elementi (NJ) o ai due valori classici (NK). I
  valori zero, metà, uno sono gli insiemi superiori del frame di Kripke a due nodi della SEP e di
  `no_lem`. Il `propext` stampato per le dimostrazioni di correttezza viene dai controlli finiti per casi
  (`decide`); non è il terzo escluso. L'esempio classico "alcuni irrazionali a, b hanno a^b razionale"
  non è formalizzato (il Lean di base non ha i reali); la sua forma, esistenza per casi su una
  proposizione non decisa, è `exists_by_cases_lean`. Brouwer 1908 è stato letto il
  2026-12-24 nel testo olandese e nella traduzione di van Atten e Sundholm (arXiv:1511.01113). Dice che il
  terzo escluso è "as yet not reliable" nei sistemi infiniti e affidabile in quelli finiti, e lascia
  incerto se sia "unconditionally valid". Non contiene formule né un calcolo: la formula "non non (A o non
  A)" e le parole "not valid" vengono dalla SEP, e così l'assenza dell'eliminazione della doppia
  negazione, che l'articolo non enuncia come legge (la sua nota 9 dice solo che la dimostrazione indiretta
  non dipende dal solo principio di contraddizione); la dimostrazione per casi è una formula nostra, da
  A0064. La conferenza di Hilbert del 1927 nella traduzione di van Heijenoort non è stata letta
  direttamente; Hilbert è citato dal testo tedesco del 1928.
- A0066-A0069, formalizzazioni precedenti (ricerca del 2026-12-07): la ricerca di repository di GitHub
  ("theological fatalism": 0; "foreknowledge": 10, nessuno una formalizzazione; "foreknowledge free
  will": 1, non lo è; "euthyphro": 9, testi e saggi, nessuno una formalizzazione; "divine command": 31,
  nessuno pertinente; "euthyphro" con linguaggio Lean: 0; "fatalism" con linguaggio Lean: 0); la ricerca
  di codice di GitHub ("foreknowledge" in file Lean: 21, due pertinenti, REL_05.lean di
  SituationistAI/philosophy e ForeknowledgeDiscrimination.lean di moritzbrantner/formal-logos, il secondo
  una diagnostica sui frame di conoscenza, non l'argomento fatalista; in file Isabelle: 0; in file Coq:
  0; "euthyphro" in file Lean: 7, tutti in moritzbrantner/formal-logos; in file Isabelle e Coq: 0;
  "fatalism" in file Isabelle: 1, un esercizio nell'introduzione a Isabelle di B. Blumson, sull'argomento
  fatalista proposizionale, non sulla prescienza); l'API di arXiv ("theological fatalism": 0;
  foreknowledge e "free will": 3, nessuno una formalizzazione, uno sulla prescienza nella fisica
  relativistica, arXiv:2609.00075; "euthyphro": 0; "divine command": 1, non una formalizzazione);
  OpenAlex ("theological fatalism formalization", "euthyphro dilemma formal logic", "foreknowledge free
  will modal logic proof assistant": nessun lavoro verificato a macchina tra i primi risultati). Letti:
  REL_05.lean (Lean 4, World, Choice, Knows dichiarati come `axiom`; Proposizione 3.1, Teorema 3.2,
  Corollari 3.3-3.4, Proposizione 3.5) e formal-logos EuthyphroDilemma.lean e
  Results/Ethics/Euthyphro/Solution.lean (Lean 4, `DependenceFrame` con una relazione primitiva di
  dipendenza costitutiva, modelli finiti).
- A0066-A0067, confronto con REL_05: la premessa fatalista di REL_05 ("la conoscenza di Dio in ogni
  alternativa aperta è com'è nel mondo attuale") svolge il ruolo di `fixity` più `infallible`, e le sue
  alternative aperte il ruolo dei mondi accessibili tramite `R`; la sua Proposizione 3.1 è
  `fixity_valid` e il suo Corollario 3.3 è `fixity_inconsistent_with_alternatives`. Due differenze:
  REL_05 dichiara il proprio quadro con `axiom`, quindi la sua tesi di consistenza è un modello finito
  separato (Proposizione 3.5), mentre qui ogni premessa è un'ipotesi e `#print axioms` non ne stampa
  nessuno; e REL_05 non separa la necessità della conseguenza da quella del conseguente, che è il passo
  su cui Erasmo e Lutero si contrappongono. Nessuna divergenza nei verdetti.
- Codifica di A0066-A0067: la necessità è verità in ogni mondo accessibile (Core `Box`), con il frame
  lasciato aperto tranne che nei controesempi, che usano il frame universale (S5): la fallacia di ambito
  non è un artefatto di una logica modale debole. La "necessità dell'ora" e la necessità del passato non
  ricevono una semantica temporale: `fixity` è l'unica premessa "se Dio sapeva in anticipo, è necessario
  che Dio sapesse in anticipo", che è ciò che la premessa 2 della SEP apporta al passo 3. L'immutabilità
  di Lutero è la premessa più forte che la conoscenza di Dio sia necessaria senz'altro. La principale
  replica di Boezio stesso, che Dio non è nel tempo (SEP, Sez. 2.3), nega che la credenza di Dio sia un
  fatto passato; non è formalizzata oltre l'osservazione in `fixity_inconsistent_with_alternatives`. La
  Predestination, God's Foreknowledge and Future Contingents di Ockham non è stata letta direttamente; la
  sua posizione è riportata dalla SEP. Erasmo è citato dal latino della Opera omnia di Leida (1706), vol.
  IX, col. 1232 (sezioni B-C; colonna e parole controllate sull'immagine della pagina il
  2026-12-24); le rese inglesi nei commenti sono nostre. Lutero è citato dalla traduzione di H. Cole
  (1823). La "necessity of immutability, not of compulsion" (Lutero, Parte I) mantiene l'azione voluta e
  rinuncia alla capacità di agire altrimenti: nel vocabolario di A0066 nega l'uso di `pap` come condizione
  della libertà che sta a cuore a Lutero, il che qui non è un'ulteriore premessa formale.
- Codifica di A0068: l'argomento di Socrate usa un predicato `loved_because` sulle PROPRIETÀ, così che
  "perché" non sia chiuso rispetto alla coestensione; la definizione di Eutifrone letta come identità
  (`holy = god_loved`) è ciò che lo rende chiuso; con la mera coestensione le tre tesi hanno un modello.
  Il dilemma moderno usa tre etichette per il fondamento della bontà (`Ground`); i suoi costi sono
  premesse, tranne il primo, che è derivato da "la bontà è ciò che è voluto, in ogni mondo" e "la volontà
  avrebbe potuto scegliere c". Il dilemma è enunciato per la volontà di Dio; il testo di Platone parla di
  pietà e dell'amore degli dèi.
- Codifica di A0069: la natura è un predicato degli atti per mondo, necessaria quando è la stessa in ogni
  mondo. formal-logos distingue una lettura letterale dei corni ("approvato perché buono") da una lettura
  delle conseguenze ("la bontà uno standard indipendente"); nella lettura letterale la replica
  dell'identità accetta il primo corno e ne nega la presunta conseguenza, nella lettura delle conseguenze
  nega la copertura. Le etichette di A0069 codificano solo la lettura delle conseguenze: `Ground.external` è
  "uno standard indipendente da Dio", quindi la replica nega l'esaustività. Con il corno letterale "voluto
  perché buono" lo stesso modello ha volontà e bontà coincidenti in ogni mondo (la traccia estensionale di
  quel corno, `third_way_consistent`) e il costo (indipendenza) falso; è lo stesso verdetto su una
  premessa diversa. Lo stesso "perché" non è codificato in A0069. Adams (1987, 1999) e Alston (1990) non
  sono stati letti direttamente; sono riportati dalla IEP e dalla SEP.
- A0070-A0073, formalizzazioni precedenti (ricerca del 2026-12-07): la ricerca di repository di GitHub
  ("sufficient reason": 14, uno un PDF di un argomento in deduzione naturale contro il PSR, nessuno
  verificato a macchina; "principle of sufficient reason": 3; "cosmological argument": 0; "argument from
  contingency": 0; "identity of indiscernibles": 1, non una formalizzazione; "leibniz clarke": 2, un testo
  e un notebook NLP; copleston: 3, nessuno pertinente; "sufficient reason", "cosmological argument" e
  indiscernibles con linguaggio Lean o Isabelle: 0); la ricerca di codice di GitHub ("sufficient reason"
  in file Lean: 24, di cui moritzbrantner/formal-logos ha quelli pertinenti, e
  Duncan-Haywood/oss-monorepo un teorema `contingency` di una riga per modus ponens; in file Isabelle: 5,
  nessuno pertinente; in file Coq: 38, non esaminati uno per uno; indiscernibles in file Lean: 62, per lo
  più matematica (spazi metrici, indiscernibili della teoria dei modelli), con mdnestor/MiscLean
  identity_of_indiscernibles.lean e formal-logos PureIndiscernibility.lean pertinenti; in file Isabelle:
  11, spazi metrici e la voce AFP PLM; copleston in file Lean: 0; "leibniz clarke" in file Lean: 4, tutti
  in formal-logos; cosmological in file Isabelle: 9, tra cui Leibniz-Cosmological/*.thy del repository
  GoedelGod, che formalizza l'argomento di Leibniz dal MOTO con un postulato "Whole", non l'argomento
  dalla contingenza); l'API di arXiv ("sufficient reason": 88, per lo più spiegazioni di machine
  learning; "cosmological argument": 27, uno un'analisi formale al primo ordine di Tommaso e del Kalam,
  arXiv:1202.3635, nessun assistente di dimostrazione nominato nell'abstract; "identity of
  indiscernibles": 18, fisica e filosofia, nessuno una formalizzazione; "leibniz clarke": 1; copleston:
  0; "argument from contingency": 0); OpenAlex ("copleston russell contingency formalization", "leibniz
  clarke shift argument formal", "identity of indiscernibles proof assistant", "principle of sufficient
  reason formalization isabelle": nessun lavoro verificato a macchina tra i primi risultati). Letti:
  formal-logos TruthCore/Causality/ContingentTotalityCause.lean e il suo Solution.lean
  (`necessaryCause`, `necessaryBeing`), TruthCore/Space/TranslationBoundary.lean e il suo Solution.lean
  (`controls`), la nota di corpus spatial-reason-sufficiency.json, e
  TruthCore/Causality/PureIndiscernibility.lean; MiscLean identity_of_indiscernibles.lean; GoedelGod
  Leibniz.thy.
- A0070, confronto con formal-logos: `necessaryCause` prende come premesse che ogni concreto contingente
  attuale sia parte di un tutto selezionato (`ContingentsCovered`) e che una causa attuale del tutto stia
  fuori dalle sue parti (`ExternalWholeCause`), e conclude che la causa è necessaria; `copleston_valid`
  prende `psr_whole` (un ente è la ragione di ogni ente contingente) e `no_self_reason`, e conclude che
  la ragione non è contingente. L'esternalità lì è una premessa e qui è derivata da `no_self_reason`; qui
  non c'è mereologia. Nessuna divergenza nei verdetti.
- Codifica di A0070-A0071: la contingenza è modale (un mondo in cui l'ente non esiste); "non può non
  esistere" ne è la negazione, quindi la conclusione è "in nessun mondo esso manca di esistere", che
  classicamente è "esiste in ogni mondo". La "ragione" del dibattito è una relazione primitiva; la
  distinzione di Copleston tra una causa e una ragione sufficiente (p. 138) non è codificata.
  Che ogni ente contingente abbia una ragione nel modello di `russell_just_there` è una scelta del modello,
  non una concessione di Russell: egli ammette che si cerchi la causa di un oggetto particolare (p. 139) e
  nega che lo scienziato assuma "that everything has a cause" (p. 142).
  `copleston_regress_valid` usa `Classical.choice` (da `wf_min` e dal decidere se una ragione sia la cosa
  stessa); `copleston_valid` non usa alcun assioma. Il passo della madre è lo scambio di quantificatori:
  la SEP chiama l'accusa una fallacia di composizione e nota che alcune inferenze parte-tutto valgono in
  virtù di ciò che le parti sono (il muro di mattoni); il verdetto riguarda solo la forma. Il punto (b) di
  Russell è codificato come uno spazio di mondi contenente ogni combinazione di cose esistenti; che
  "necessario" si applichi solo alle proposizioni analitiche non è ulteriormente formalizzato, né lo è la
  questione, sollevata nel dibattito, se "essere necessario" abbia significato. Le citazioni sono dalla
  ristampa del 1957 in Why I Am Not a Christian (pp. 133-142); la SEP cita la ristampa del 1964 in Hick
  (ed.), p. 175, per "just there".
- Codifica di A0072: i mondi portano una famiglia di qualità, la traslazione è una mappa che le preserva
  tutte, e "spazio assoluto" è l'unica premessa secondo cui il mondo attuale traslato è un altro mondo. Il
  PSR è la lettura contrastiva di Leibniz: una scelta di w rispetto a un v distinto richiede una qualità
  di w assente in v. Clarke professa il PSR a parole ("Undoubtedly nothing is, without a sufficient
  reason", Terza replica, sez. 2), e Leibniz dice che egli "grants it only in words, and in reality denies
  it" (Terzo scritto, sez. 2); il modello codifica la ragione volitiva di Clarke (qualunque cosa Dio
  scelga, egli la vuole) e mostra che il principio contrastivo vi fallisce. Lasciar cadere soltanto il
  PSR non ripristina la consistenza: `shift_pii_inconsistent` non richiede alcun PSR, e Clarke respinge
  anche il PII (Quarta replica, sez. 5-6). L'edizione del 1717 è citata dalla scansione dell'Internet
  Archive (inglese nelle pagine dispari); l'edizione di Alexander del 1956 non è stata letta direttamente;
  la SEP dà le pagine di Alexander. La versione temporale (perché il mondo non sia stato creato prima)
  non è formalizzata. Il teorema di covarianza di formal-logos usa Mathlib e coordinate reali; A0072 è Lean
  di base con una traslazione astratta.
- Codifica di A0073: la famiglia ha una qualità intrinseca (sfera di ferro di quel diametro, colore e
  temperatura) e una qualità relazionale (a quella distanza da un'altra sfera). Black 1952 non è stato
  letto direttamente; lo scenario e le repliche sono riportati dalla SEP. Se il mondo di Black sia
  possibile, e quali proprietà siano "non banalizzanti", è al di fuori dei verdetti.
- A0074-A0078, formalizzazioni precedenti (ricerca del 2026-12-07): la ricerca di repository di GitHub
  ("trolley problem": 207, giochi, simulatori e benchmark per LLM; "double effect": 355, nessuno una
  formalizzazione etica; "chinese room": 175, simulazioni e racconti; "searle chinese room": 6; "turing
  test formal": 10; "imitation game turing": 19; con linguaggio Lean, Isabelle o Coq: "trolley" 1 in
  Lean, un benchmark di retrieval, 0 in Isabelle e Coq; "double effect", searle, "chinese room", "turing
  test" 0); la ricerca di codice di GitHub (trolley in file Lean: 152, tra cui
  moritzbrantner/formal-logos TruthCore/Ethics/Trolley.lean e TrolleyRowe.lean con i loro Solution.lean,
  inventor1975/ZTL lean/Trolley.lean, imbue-bit/phiLean philib/Problems/Trolley.lean e
  SituationistAI/philosophy ETH_03.lean; "double effect" in file Lean: 7, formal-logos e il nostro
  A0020 (ora in tollens-debates), il resto non correlato; in file Isabelle e file Coq: 0; trolley in file Isabelle: 1,
  l'introduzione di una tesi; footbridge in file Lean: 10, gli stessi moduli sul carrello; "chinese room"
  in file Lean: 6, di cui formal-logos TruthCore/Alternatives/ChineseRoom.lean e il suo Solution.lean sono
  formalizzazioni, SituationistAI MND_26.lean ne prende i risultati come assiomi, il resto sono menzioni;
  in file Isabelle: 0; "turing test" in file Lean: 6, nessuno una formalizzazione del criterio di Turing;
  "imitation game" in file Lean: 3, non correlati); l'API di arXiv ("doctrine of double effect": 3, tra
  cui Govindarajulu e Bringsjord, arXiv:1703.08922, un calcolo degli eventi cognitivo deontico automatico
  che permette lo scambio e vieta la spinta; "trolley problem" e logic: 4; "chinese room": 20, uno con
  formal: 2, nessuno verificato a macchina; "turing test" e "chinese room": 7; "imitation game" e
  formalization: 2, non correlati); OpenAlex ("doctrine of double effect automated reasoning": lo stesso
  lavoro di automazione in cima, nulla di verificato a macchina; "chinese room argument formal logic
  reconstruction", "searle chinese room modal reductio", "turing test sufficient condition
  formalization": nessun lavoro verificato a macchina tra i primi risultati). La SEP menziona Damper
  2006, la stanza cinese "reconstructed as a modal 5 step reductio" (non verificato a macchina, non
  letto). Letti: formal-logos Trolley.lean e il suo Solution.lean, ChineseRoom.lean e il suo
  Solution.lean; ZTL Trolley.lean; phiLean Trolley.lean (un modello utilitarista in cui tirare la leva è
  obbligatorio); SituationistAI ETH_03.lean (ogni regola che soddisfa tre condizioni di adeguatezza
  concorda con una "doctrine of the redirected threat") e MND_26.lean.
- A0074-A0075, confronto: formal-logos descrive quattro scenari come grafi causali e lascia che ciascun
  principio governi un'assegnazione di permissibilità; A0074-A0075 prendono i fatti del caso (`kills`,
  `alt_kills`, `means`, `fewer`, `deflects`, `infringes`) come predicati stipulati di cinque atti, con il
  conducente di Foot aggiunto e il trapianto mantenuto. I verdetti condivisi concordano: il doppio
  effetto dà scambio sì, passerella no (formal-logos `doubleEffectTriad`, qui `dde_common_verdicts`); il
  verdetto della passerella esclude il principio dei numeri (`footbridgeVerdictExcludesAC`, qui
  `numbers_footbridge_inconsistent`); il verdetto dello scambio esclude un divieto di uccidere
  (`switchVerdictExcludesCausalNoKilling`, qui `bystander_refutes_thesis_one`, con la tesi più ristretta
  (I) di Foot che uccidere uno è peggio che lasciar morire cinque); sull'anello la lettura causale del
  doppio effetto vieta e la deviazione permette (`doubleEffectLoop`, qui `loop_refutes_means_ban` e
  `thomson_1985_verdicts`). formal-logos ha anche una lettura intenzionale del doppio effetto che permette
  l'anello; qui `means` è il test controfattuale di Thomson ("l'agente ha bisogno dell'uno"), quindi
  l'anello conta come mezzo e la lettura intenzionale non è codificata. ZTL `bridges_refuted_pair` è
  `doing_numbers_inconsistent` con la tesi di Foot al posto di "non uccidere"; l'obbligo utilitarista di
  tirare di phiLean è la metà di `numbers` relativa allo scambio. Nessuna divergenza. Nuovi qui: i due
  casi di Foot stessa (`foot_driver_and_transplant`), il principio dei diritti di Thomson del 1985 come
  enunciato a p. 1409, e l'insieme di premesse del 2008.
- Codifica di A0074-A0075: Foot 1967 non è stato letto direttamente; i suoi casi e la sua tesi sono citati da
  Thomson 1985 (repository aperto della Yale Law School, letto per intero) e dalla SEP. Thomson 1976 e
  2008 non sono stati letti direttamente: il 1976 è riportato dalla SEP e da Thomson 1985, che ne
  riformula l'argomento; il 2008 dalla SEP ("Doing vs. Allowing Harm", Sez. 3) e da Rechnitzer, "Turning
  the trolley with reflective equilibrium" (Synthese 200, 2022, ad accesso aperto), che ne cita i
  principi con le pagine. La voce della SEP "Doctrine of Double Effect" dà Thomson 2008 come pp. 201-12;
  Crossref e la voce della SEP "Doing vs. Allowing Harm" danno 36(4), pp. 359-374, qui usate. Il doppio
  effetto è codificato da due clausole: una morte intesa come mezzo è vietata, una morte prevista come
  effetto collaterale è permessa quando l'atto si conclude con meno morti (proporzionalità); la sua
  condizione sull'atto stesso è assunta come soddisfatta in ogni caso. Chi abbia quale dovere (la
  responsabilità speciale del conducente, Thomson 1985, p. 1397) non è codificato, né lo è il caso
  "cinque su ogni binario" di Kamm. I file sull'aborto di tollens-debates usano le stesse distinzioni: uccidere contro
  lasciar morire (`Debates/Abortion/Phase2Thomson.lean`, KL1-KL3) e doppio effetto sulla craniotomia
  (`Debates/Abortion/Phase2Additional.lean`, DE1).
- Codifica di A0076-A0077: i sistemi sono un tipo, `runs`, `formal`, `semantics`, `mind` predicati, e ogni
  tesi della forma "X è (non è) sufficiente per Y" è il `Sufficient` del Core. La premessa di Searle
  secondo cui i programmi sono "entirely defined by their formal structure" è codificata come "tutto ciò
  che ha la struttura formale esegue il programma": la direzione di cui il sillogismo ha bisogno. La
  premessa del 1984 "Brains cause minds" è usata solo per la seconda conclusione, che non è
  formalizzata. La risposta di Searle alla replica del sistema è codificata con una premessa di
  ereditarietà dalla parte al tutto, come in formal-logos (`UnderstandingInherits`); il modello della
  mente virtuale la fa fallire. Il commento di Dennett (BBS 1980, pp. 428-430) e quello di Hofstadter (p.
  433) sono stati letti nel numero di BBS; Consciousness Explained (1991) e The Mind's I (1981), che
  ristampa l'articolo di Searle con le riflessioni di Hofstadter, non sono stati letti direttamente (solo
  copie in prestito). La SEP elenca Dennett tra coloro che hanno sostenuto la replica del sistema e tra
  coloro che hanno appoggiato versioni della replica del robot.
- Codifica di A0078: Turing non scrive "se una macchina supera il test, pensa"; sostituisce la domanda e fa
  una previsione sull'uso (p. 442). La SEP elenca quattro letture del test (necessario e sufficiente,
  logicamente sufficiente, criteri defettibili, sostegno probabilistico); A0078 prende quella logicamente
  sufficiente per l'inconsistenza e mostra che la lettura nomica è consistente con la stanza.
  L'argomento di Jefferson è codificato attraverso la parafrasi di Turing stesso ("the only way by which
  one could be sure that a machine thinks is to be the machine"), non attraverso la conferenza di
  Jefferson del 1949, che non è stata letta. L'"originate" di Lovelace è codificato come "fa qualcosa che
  non gli è stato ordinato o insegnato"; l'ulteriore risposta di Turing, che le macchine lo sorprendono,
  non è formalizzata. Turing 1950 è citato dalla scansione di Mind dell'Internet Archive (pp. 433-460).
- A0079-A0086, formalizzazioni precedenti (ricerca del 2026-12-07): la ricerca di repository di GitHub
  ("tractatus lean": 2, ckitidle/lean-tractatus-logico-philosophicus e safix-afk/lean-wittgenstein;
  "tractatus isabelle" e "tractatus coq": 0; "wittgenstein formalization": gli stessi 2; "kripkenstein":
  0; "quus": 28, nessuno sull'argomento di Kripke; "private language argument": 12, tra cui
  lawrenceteo/CF-Entry-0001, un enunciato di Mathlib sulle proiezioni su sottospazi che il suo README
  chiama una confutazione dell'argomento, non una formalizzazione delle sue premesse; "rule following
  wittgenstein": 1, il codice di un articolo di machine learning; "wittgenstein turing contradiction": 0;
  "paraconsistent lean": 3, nessuno sullo scambio del 1939); la ricerca di codice di GitHub non era
  disponibile senza un account (non eseguita); l'albero dei file di moritzbrantner/formal-logos (Lean 4),
  esplorato cercando Wittgenstein, rule, private, criterion, self-application, explosion; l'API di arXiv
  (tractatus e formalization: 1, non correlato; kripkenstein: 0; quus: 0; "private language" e
  wittgenstein: 0; wittgenstein, turing e contradiction: 0; "rule following" e wittgenstein: 5, nessuno
  verificato a macchina; wittgenstein e lean: 0); OpenAlex (Kripke quus formal; private language
  argument formal logic; Wittgenstein paraconsistent contradiction Turing; self-refutation Tractatus
  6.54: nulla di verificato a macchina tra i primi risultati; i due articoli sullo scambio del 1939 qui
  usati). Letti: il README di ckitidle, la sua tabella di classificazione (526 proposizioni; 4.003, 6.53
  e 6.54 classificate "elucid" e fuori dalla formalizzazione; 4.06 formalizzata come un teorema secondo
  cui una proposizione elementare è vera proprio quando sussiste lo stato di cose che raffigura) e le sue
  note sulla scala ("the formalization treats them as meaningful propositions", e lo registra come
  premessa dell'intero progetto); l'unico file Lean di safix-afk (un segnaposto, nessuna
  formalizzazione); formal-logos TruthCore/German/Wittgenstein/RuleFollowing.lean con
  TruthCore/Results/Wittgenstein/InterpretationRegress/Solution.lean,
  TruthCore/Logic/CorrectionCriterion.lean con la sua nota di ricerca
  docs/notes/wittgenstein-criterion-and-correctness.md, TruthCore/Logic/SelfApplication.lean e
  TruthCore/Results/Logic/Verificationism/SelfApplication/Solution.lean; il registro di lettura del
  Tractatus di formal-logos dice che 6.53-6.54 sono state lasciate a un punto successivo e che per esse
  non è stato costruito alcun modulo Lean.
- A0079-A0086, confronto. A0079: lo schema di autoapplicazione di formal-logos (`Norm.selfApplication`,
  `not_holds_and_acceptable`: una norma la cui stessa formulazione rientra nel suo ambito e non soddisfa
  il suo standard non è al tempo stesso valida e accettabile) è lo stesso teorema di `self_application`
  del Core, con "accettabile" per lo status rivendicato; la sua istanza verificazionista ha la forma che
  A0079 dà al Tractatus. Nessuna divergenza; l'istanza del Tractatus, le letture di A0080 e il collegamento
  con Nietzsche sono nuovi. A0083: formal-logos formalizza una ricostruzione diversa di PI 201, il
  regresso dell'interpretazione (nessun elemento è determinato se ciascuno è determinato solo tramite
  un'interpretazione determinata e le interpretazioni non proseguono senza fine); A0083 è l'argomento del
  registro finito di Kripke, che quel modulo non contiene. I due concordano sulla forma della via
  d'uscita: la lettura diagnostica di formal-logos lascia cadere "determinato solo tramite
  un'interpretazione", il modello del significato primitivo di A0084 lascia cadere "riduzione al
  registro". A0085: il criterio di correttezza di formal-logos (un criterio esatto su dati assegnati esiste
  esattamente quando stati con gli stessi dati concordano sulla correttezza) è un profilo analitico, non
  l'argomento; con "l'impressione di seguire" come dati dà la forma di PI 202 di A0085: se sembrare di
  seguire e seguire possono divergere sulla stessa impressione, nessun criterio basato sulle sole
  impressioni è esatto. Nessuna divergenza. A0081-A0082: nulla di verificato a macchina trovato sullo scambio
  del 1939; la semantica di LP è quella di A0058.
- Codifica di A0079-A0080: "ha senso" e "raffigura un possibile stato di cose" sono due predicati con il
  criterio come premessa, quindi il teorema non dipende da alcuna teoria della raffigurazione.
  `book_not_pictures` è la premessa secondo cui le proposizioni del libro riguardano la forma logica e il
  mondo come un tutto (4.12, 6.45), non proposizioni elementari o empiriche; la premessa dottrinale è
  presa per il criterio stesso (`crit_true`), il caso minimo. La lettura tradizionale non è attribuita a
  un singolo autore: la SEP la descrive come le letture che accettavano "the existence of that which is
  unsayable"; "Was he trying to whistle it?" di Hacker (2000) non è stato letto. Diamond 1988 non è stato
  letto direttamente: è citato dalla sua ristampa in The Realistic Spirit (1991, p. 181) come riportata
  da Boongaling (Principia 24, 2020, ad accesso aperto), con i tre impegni di Bronzo (2012). Il Tractatus
  è citato nella traduzione di Ogden dall'edizione a fronte di Klement.
- Codifica di A0081-A0082: le Lectures on the Foundations of Mathematics (1976) non sono state lette
  direttamente (solo copie in prestito); le citazioni di LFM 209, 211, 212, 217, 218 e 220 sono prese da
  Berg Matthiasson 2020 e Vanrie 2024, entrambi letti per intero nelle loro versioni ad accesso aperto.
  Gli appunti sono appunti di studenti (Bosanquet, Malcolm, Rhees, Smythies), non testo scritto da
  Wittgenstein o da Turing. `holds` è una valutazione degli enunciati del calcolo nel mondo a cui è
  applicato; il dilemma di Wittgenstein di LFM 212 (una legge naturale sbagliata, o un errore di calcolo)
  e la terza possibilità di Chihara (un calcolo non corretto) sono riportati, non formalizzati. La
  lettura di Vanrie (Wittgenstein esamina che cosa significhi la tesi di Turing, invece di negarla) è
  riportata nella pagina; i verdetti non decidono tra essa e quella di Berg Matthiasson.
- Codifica di A0083-A0084: una funzione è `Nat -> Nat -> Nat`; un registro dell'uso passato è una lista
  finita di calcoli (x, y, risposta); `Fits` dice che una funzione dà ogni risposta registrata. La
  funzione deviante di `finite_record_underdetermines` è quus generalizzato: uguale alla funzione data su
  ogni coppia sotto una soglia che supera ogni argomento registrato, diversa da essa sulla coppia (soglia,
  soglia). `uniqueness` è enunciata punto per punto (due funzioni intese concordano su ogni argomento), il
  che evita l'estensionalità delle funzioni. Le repliche di Kripke sono citate dall'edizione di Harvard
  del 1982 (scansione dell'Internet Archive), con le pagine come stampate. Se l'argomento sia di
  Wittgenstein, e la soluzione scettica di Kripke (condizioni di asseribilità e comunità), non sono
  formalizzati.
- Codifica di A0085-A0086: `check r` è un predicato primitivo ("c'è un controllo di r indipendente
  dall'impressione di seguirla"); la forma di PI 202 lo sostituisce con occasioni in cui sembrare di
  seguire e seguire possono divergere. Gli autori della SEP leggono 258 come riguardante il significato
  del segno, non la memoria o il controllo, e respingono la lettura Ortodossa; i verdetti valgono solo
  per le premesse Ortodosse. PI è citato dalla quarta edizione rivista (Anscombe, Hacker e Schulte, 2009,
  scansione dell'Internet Archive). Ayer 1954 e Kenny 1973 non sono stati letti direttamente: Kenny è
  citato dalla SEP. Il collegamento con il cogito (A0053) è che entrambi poggiano su un accesso in prima
  persona su cui il parlante non può sbagliarsi; i teoremi di A0053 non sono usati.

## File Lean

- `Proofs/Classics/GoedelOntological.lean` - A0028, A0029: l'argomento ontologico di Goedel, variante di
  Scott (valido nella logica KB, consistente, collasso modale; un controesempio in K) e la definizione
  originale di essenza di Goedel (inconsistente in K). Una riproduzione indipendente a partire dagli
  assiomi pubblicati; esiste anche un port in Lean 4 dello studio Isabelle/HOL (Benzmueller,
  arXiv:2609.26806), si veda `classics/README.md`.
- `Proofs/Classics/Condorcet.lean` - A0030: il paradosso di Condorcet (calcolato).
- `Proofs/Classics/Anselm.lean` - A0031: l'argomento di Anselmo (Proslogion II) nella lettura di
  Oppenheimer-Zalta, la semplificazione di Prover9 (valida solo con "maggiore di" atomico: un
  controesempio senza di esso, come ha trovato Blumson) e le premesse PVS di Rushby; A0032: l'isola di
  Gaunilone, stessa forma valida, bloccata dalla premessa dell'assenza di massimo.
- `Proofs/Classics/Aquinas.lean` - A0033: la Prima via (valida con la premessa sul regresso come buona
  fondatezza; una catena infinita senza di essa; nessuna unicità); A0034: la Tertia via (il passo a "in
  qualche tempo nulla esisteva" invalido, uno scambio di quantificatori; valido con un numero finito di
  cose, inizi e un passato infinito; il regresso dei necessari causati decisivo); A0035: Hume, Dialoghi Parte
  IX (una catena infinita è consistente, il tutto non deve necessariamente avere una causa quando ogni
  parte ne ha una, l'universo materiale come essere necessario è consistente con le premesse della
  Tertia via). Lavoro nuovo, non calibrazione: si veda `classics/README.md`.
- `Proofs/Classics/Kant.lean` - A0036: la Formula della legge universale, lettura della contraddizione
  pratica: la massima della promessa menzognera vietata (valido; ogni premessa decisiva; le premesse
  hanno un modello in cui la promessa onesta supera il test), lo stesso verdetto della formalizzazione in
  Isabelle di Singh; A0037: l'assassino alla porta di Constant, "non mentire mai", "proteggi l'innocente" e
  "la verità tradisce" inconsistenti, con tre modelli consistenti (Kant 1797 mantiene "non mentire mai",
  Constant lo lascia cadere, la seconda linea di Kant mette in dubbio il caso); A0038: lo stesso atto sotto
  due descrizioni riceve due verdetti (un modello).
- `Proofs/Classics/Descartes.lean` - A0039: Meditazione V, valida quando l'esistenza è un predicato di
  oggetti del pensiero; A0040: con l'esistenza come quantificatore (Kant), la premessa definitoria dà solo
  "se un essere sommamente perfetto esiste, esiste necessariamente"; la conclusione incondizionata ha un
  controesempio.
- `Proofs/Classics/Spinoza.lean` - A0041: Etica I, P5, P7, P11 (prima dimostrazione) e P14 validi da
  premesse esplicite; ciascuna di P7, P11, P14 richiede una premessa che non figura tra le definizioni e
  gli assiomi di Spinoza (ogni cosa ha una causa; un Dio è tra le cose concepite; ogni sostanza ha un
  attributo), P5 richiede due letture di attributo; Assioma 7 non usato; controesempi per queste
  tre premesse e per le due letture di attributo (uno dei due in A0042), nessuno per le letture di Def. 1,
  Def. 3 e Ass. 4. A0042: l'obiezione di Leibniz a P5 (attributi c, d e d, e) è un modello consistente, bloccato
  solo da "ogni attributo esprime l'intera essenza".
- `Proofs/Classics/Evil.lean` - A0043: il migliore dei mondi possibili di Leibniz, valido, con "esiste un
  mondo migliore" decisiva (un controesempio senza massimo) e, nella lettura più forte di Leibniz,
  "nessun mondo migliore" inconsistente con la creazione; A0044: la triade di Mackie con le sue due
  premesse aggiuntive (e "un mondo senza male è possibile") inconsistente; A0045: la difesa del libero
  arbitrio di Plantinga, un modello consistente che falsifica "nessun limite" e la premessa
  dell'eliminazione non qualificata (restringere soltanto "nessun limite" non basta); A0046: "molto male,
  dunque non il migliore" invalido, valido con una premessa di confronto che contraddice A0043. Il problema
  evidenziale del male è fuori dal vocabolario dei verdetti.
- `Proofs/Classics/Paley.lean` - A0047: l'orologio di Paley come deduzione, valido, la premessa universale
  "tutto ciò che mostra adattamento ha un progettista" decisiva (l'orologio da solo non arriva alla
  natura); A0048: come inferenza alla migliore spiegazione, valido solo se il disegno batte ogni rivale,
  invalido con la selezione naturale di Darwin come candidato che spiega altrettanto bene l'adattamento;
  A0049: Hume, le premesse consistenti con molti progettisti e con uno imperfetto, e, se la mente del
  progettista è essa stessa adattata, inconsistenti con "nessun regresso all'infinito".
- `Proofs/Classics/Pascal.lean` - valori con un massimo infinito; A0050: la scommessa valida sotto la
  regola "compi l'atto di valore atteso strettamente massimo" per qualsiasi probabilità positiva, la
  ricompensa infinita e la probabilità positiva decisive; A0051: due dèi che promettono ricompense
  infinite, nessuna scommessa strettamente migliore, la regola non seleziona nulla senza una premessa di
  spareggio; A0052: le strategie miste di Hajek, qualsiasi probabilità positiva di scommettere dà valore
  atteso infinito, quindi scommettere senza riserve non è favorito.
- `Proofs/Classics/Cogito.lean` - A0053: "penso, dunque sono" valido nella logica classica, dove non
  richiede alcuna premessa perché si presuppone che il nome "io" denoti; invalido in una logica libera
  (un nome non denotante di cui vale "pensa"); valido lì con Principi I.10 "per pensare bisogna
  esistere", che nella logica libera negativa del Core è "pensa è atomico"; A0054: Lichtenberg, "si
  verifica un pensare" non dà "c'è un pensante" (pensieri e nessun soggetto) senza "ogni pensiero ha un
  pensante", e anche con essa non un unico soggetto di tutti i pensieri (scambio di quantificatori); A0055:
  il primo paralogismo di Kant, valido se "soggetto" ha un solo senso, invalido con il soggetto reale
  nella maggiore e il soggetto logico del pensiero nella minore (equivocazione, Core), valido solo con
  una premessa ponte; A0056: Hintikka, "io non esisto" è falso ogni volta che è proferito, dato "chiunque
  proferisce esiste", non falso per la sola logica, e mostra che chi proferisce esiste, non che sia una
  sostanza.
- `Proofs/Classics/Hegel.lean` - A0057: l'obiezione del formalismo vuoto (Filosofia del diritto, par. 135
  annotazione, come ricostruita da Freyenhagen 2011): nella codifica di A0036, "non vi sia proprietà
  privata" e il furto descritto senza l'istituzione superano il test di universalizzazione; il furto è
  vietato solo con le premesse di contenuto "possedere presuppone la proprietà" e "il furto universale
  abolisce la proprietà" (la dimostrazione è quella di A0036), e lo stesso atto sotto due descrizioni riceve
  due verdetti (come in A0038); A0058: l'esplosione è valida nella logica classica, e nella LP di Priest (tre
  valori) una contraddizione vale senza che valga tutto, il controesempio pubblicato nella SEP; leggere
  Hegel come dialeteista è l'interpretazione di Priest, contestata da altri.
- `Proofs/Classics/Nietzsche.lean` - A0059: l'eterno ritorno degli appunti (WP 1066), un numero finito di
  stati, un tempo infinito e una legge deterministica danno uno stato che ricorre e una serie che si
  ripete per sempre (piccionaia, dimostrata nel Lean di base); invalido senza un numero finito di stati
  (Simmel 1907: tre ruote, un numero finito di elementi, la configurazione allineata non ritorna mai), e
  lo stato presente non deve necessariamente ritornare; esiste una formalizzazione in Mathlib degli
  stessi due verdetti, che concorda; A0060: da "ha avuto origine dal motivo M" a "non valido" invalido (La
  gaia scienza 345), valido con una premessa ponte (la lettura di Leiter attraverso gli effetti), la
  lettura epistemica (Kail) dà solo "ingiustificato"; A0061: "ogni tesi è un'interpretazione e nessuna è
  vera", rivendicata come vera, è inconsistente; la tesi più debole "nessuna tesi è vera
  indipendentemente da una prospettiva" è consistente applicata a se stessa.
- `Proofs/Classics/Frege.lean` - A0062: la Legge fondamentale V, con le estensioni come oggetti dello
  stesso dominio, è inconsistente (prima derivazione di Frege, il concetto diagonale del Core), già la
  sua metà Vb, e la classe di Russell segue dalla Legge delle estensioni; Va da sola ha un modello; la
  versione per predicati della lettera di Russell è inconsistente con la comprensione illimitata; A0063:
  con le estensioni un tipo più su la Legge fondamentale V ha un modello, e rimappare iniettivamente i
  concetti sugli oggetti ripristina il paradosso; l'emendamento V' di Frege blocca l'appartenenza a se
  stessi, ha un modello con un oggetto e nessuno con due (il verdetto pubblicato di Quine e Cook,
  riprodotto per due oggetti e per ogni dominio con una mappa iniettiva che sposta ogni oggetto).
- `Proofs/Classics/Intuitionism.lean` - A0064: con il terzo escluso, l'eliminazione della doppia negazione
  e l'esistenza per casi sono valide (in Lean usano `Classical.choice`), e la deduzione naturale con il
  terzo escluso (NK) non deriva il falso; A0065: senza di esso (NJ) il terzo escluso, l'eliminazione della
  doppia negazione e la dimostrazione per casi non sono derivabili (controesempio: la catena di Heyting a
  tre elementi), mentre "non non (p o non p)" è derivabile senza alcun assioma.
- `Proofs/Classics/Foreknowledge.lean` - A0066: "Dio sa in anticipo che farò A, dunque faccio
  necessariamente A": invalido con l'infallibilità come necessità della conseguenza (controesempio in
  S5, Core), valido con la necessità del conseguente, con la conoscenza di Dio immutabile (Lutero) o con
  la necessità del passato, mediante l'assioma K; con le possibilità alternative, non libero; A0067: la
  necessità condizionata di Boezio non dà la necessità semplice; prescienza, infallibilità e capacità di
  agire altrimenti sono consistenti (Erasmo: se Giuda fosse cambiato, Dio avrebbe saputo in anticipo
  questo), con la prescienza di Dio non necessaria; la fissità con la capacità di agire altrimenti è
  inconsistente (Ockham nega la fissità). Associare gli autori a delle premesse è un'interpretazione.
- `Proofs/Classics/Euthyphro.lean` - A0068: l'argomento di Socrate (10a-11b) inconsistente con "santo" e
  "caro agli dèi" la stessa proprietà, consistente con essi soltanto coestensivi; il dilemma "arbitrario
  o indipendente da Dio" valido data l'esaustività, il corno della volontà arbitrario se la volontà
  avrebbe potuto scegliere altrimenti; A0069: la terza via (bontà fondata nella natura di Dio) consistente,
  negando l'esaustività; con la natura necessaria nessun atto contrario a essa è buono in alcun mondo; se
  la natura avesse potuto essere diversa, l'arbitrarietà ritorna.
- `Proofs/Classics/Contingency.lean` - A0070: l'argomento della contingenza di Copleston, valido con il
  principio di ragion sufficiente applicato alla totalità degli enti contingenti e "nessun ente
  contingente è ragione di se stesso" (un ente non contingente è la ragione di tutti loro), e valido
  nella lettura della catena con nessun regresso all'infinito (Core), invalido senza di esso; A0071: le
  repliche di Russell, "l'universo è semplicemente lì" un modello consistente che respinge il principio
  per la totalità, il passo della madre uno scambio di quantificatori (Core), la controreplica di
  Copleston il passo della Tertia via (A0034); con ogni combinazione di cose esistenti un mondo possibile
  nessun ente è necessario, inconsistente con le premesse di Copleston, che hanno un modello con la
  necessità fattuale.
- `Proofs/Classics/LeibnizClarke.lean` - A0072: l'argomento della traslazione di Leibniz, spazio assoluto
  inconsistente con il principio di ragion sufficiente contrastivo e la scelta di Dio, e separatamente
  con l'identità degli indiscernibili (Core); la replica di Clarke (scelta per mera volontà; due cose
  esattamente uguali sono comunque due) un modello consistente; spazio relazionale consistente con
  entrambi i principi; A0073: le due sfere di Black, un modello contro l'identità degli indiscernibili,
  debolmente discernibili; con "essere identico a x" come qualità il principio vale banalmente.
- `Proofs/Classics/Trolley.lean` - A0074: i casi di Foot (il conducente, il trapianto) e lo scambio e la
  passerella; il doppio effetto dà i verdetti comuni, il principio dei numeri è inconsistente con il
  verdetto della passerella, il doppio effetto insieme al principio dei numeri è inconsistente; i
  verdetti comuni hanno un modello. A0075: lo spettatore di Thomson confuta la tesi di Foot che uccidere è
  peggio che lasciar morire, l'anello confuta un divieto di usare come mezzo, il principio di deviazione
  di Thomson del 1985 dà i verdetti del 1985, il suo insieme di premesse del 2008 vieta anche lo
  scambio.
- `Proofs/Classics/ChineseRoom.lean` - A0076: il sillogismo di Searle (i programmi sono formali, le menti
  hanno semantica, la sintassi non basta per la semantica, dunque eseguire un programma non basta per
  una mente) è VALID; l'IA forte con la stanza è inconsistente; la stanza interiorizzata di Searle con
  l'ereditarietà dalla parte al tutto. A0077: la replica del sistema, la replica della mente virtuale e la
  replica del robot come modelli consistenti, ciascuno dei quali respinge una premessa di Searle
  nominata.
- `Proofs/Classics/Turing.lean` - A0078: il criterio di Turing come condizione logicamente sufficiente più
  le premesse della stanza di Searle è inconsistente; la parte di Turing e la parte di Searle hanno
  ciascuna un modello; la lettura nomica del criterio è consistente con la stanza; le risposte di Turing
  a Jefferson (solipsismo) e a Lovelace (parità con ciò che viene insegnato).
- `Proofs/Classics/Wittgenstein.lean` - A0079: secondo il criterio di senso del Tractatus le sue stesse
  proposizioni sono insensate (6.54), e con il criterio rivendicato come verità il libro è autoconfutante
  (autoapplicazione del Core, come in A0061); A0080: la lettura risoluta (delucidazioni, nessuna verità
  rivendicata) e la lettura tradizionale (nonsenso che mostra, il mostrare tenuto separato dalla verità)
  sono consistenti, ciò che è mostrato contato come vero non lo è; A0081: Turing nel 1939, esplosione
  classica, la derivazione di Lewis attraverso il sillogismo disgiuntivo, un calcolo esplosivo con una
  contraddizione nascosta deriva una falsità sul ponte; A0082: in LP una contraddizione vale senza
  conseguenze banali e il sillogismo disgiuntivo fallisce; A0083: il quus di Kripke, ogni registro finito
  dell'uso passato che si adatta a una funzione si adatta a due funzioni, e "nessun fatto fissa che cosa
  intendo" segue solo con la premessa che il significato si riduca a quel registro; A0084: il significato
  come fatto primitivo e la replica disposizionale come modelli consistenti; A0085: l'argomento del
  linguaggio privato nella lettura Ortodossa, e la sua forma di PI 202, VALID; A0086: la replica cartesiana
  (accesso infallibile in prima persona) e un controllo privato, ciascuno un modello consistente che
  respinge una premessa nominata.
