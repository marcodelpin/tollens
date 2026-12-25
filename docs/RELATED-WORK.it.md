[English](RELATED-WORK.md) | **Italiano**

# Lavori affini - progetti vicini a Tollens

Tollens controlla gli argomenti con l'assistente di dimostrazione Lean: le premesse sono dichiarate e
Lean dice se la conclusione ne segue. Questa pagina descrive i progetti che fanno qualcosa di simile.

Di ogni progetto abbiamo letto il README e i file su cui poggiano le nostre frasi; dei due lavori su
Goedel, il riassunto e la sintesi dell'autore. Non ne abbiamo eseguito nessuno. Se una riga è sbagliata o
superata, aprite una issue. Le righe "nostre" sono quelle di questo repository e di
[tollens-debates](https://github.com/marcodelpin/tollens-debates), che contiene i dibattiti pubblici controversi.

## Quando li abbiamo letti

[`tools/related.py`](../tools/related.py) elenca che cosa è cambiato da allora.

| Data della lettura | Progetti |
|---|---|
| 24 dicembre 2026 | Open Ontologies |
| 23 dicembre 2026 | formal, Lean Init IDE, Formalizing Philosophical Texts, Machine-Verified Ethics, formal-logos, Argdown, CMDDR, LogiKEy |
| 22 dicembre 2026 | tutti gli altri di questa pagina |

## Open Ontologies

[Open Ontologies](https://github.com/fabio-rovai/open-ontologies) (F. Rovai, MIT) è un motore per
ontologie in OWL e RDFS. Ricava conseguenze, verifica i dati rispetto a vincoli SHACL e mostra gli
effetti di una modifica prima che venga applicata.

Le derivazioni del suo ragionatore a regole
possono essere scritte in un file, il certificato, che indica la regola e le premesse di ogni passo. Un
verificatore separato, scritto in Lean, legge il certificato e lo rifiuta se un passo è sbagliato. Il progetto
stesso dice che cosa non ha un certificato: le risposte di insoddisfacibilità del suo comando per OWL DL. La sua libreria ora
sa certificarne alcune, ma [nessun comando usa ancora quella parte](https://github.com/fabio-rovai/open-ontologies/blob/main/docs/lean-certificates.md).

| Domanda | Che cosa dice il progetto |
|---|---|
| Che cosa garantisce un certificato accettato? | Con le regole predefinite, ogni conclusione è vera in ogni modello delle triple asserite: ne segue logicamente |
| Dice che le triple sono vere? | No: certifica l'inferenza e mai le premesse ("certifies the inference and never the premises") |
| E se le regole le fornisce l'utente? | Il verdetto cambia da `entailed` a `entailed_under_supplied_rules`: le regole sono assunte, non controllate ("the rules themselves are assumed, not checked") |
| Le triple nel file sono quelle dell'archivio? | Il verificatore non può saperlo: legge i file, non l'archivio né l'esecuzione ("it reads files, not the store and not the run"). Un altro comando, `certificate-check`, confronta un'impronta dei due |
| Ogni assioma dell'ontologia è usato? | No. Le regole coprono 37 delle 78 del profilo OWL 2 RL, e un assioma che nessuna regola legge non si vede ("is invisible here") |
| L'ontologia è coerente? | Un certificato accettato non lo dice, e nemmeno un'esecuzione che non trova contraddizioni |

Le ultime tre righe vengono dal suo [README](https://github.com/fabio-rovai/open-ontologies/blob/main/README.md) e dalla sua [documentazione](https://github.com/fabio-rovai/open-ontologies/blob/main/docs/lean-certificates.md). Le abbiamo aggiunte dopo che il suo
autore [ha letto questa pagina](https://github.com/fabio-rovai/open-ontologies/issues/523) e le ha indicate.

Tollens traccia lo stesso confine fra "ne segue" e "è vero". La differenza sta nel punto di partenza.
Open Ontologies parte da dati e regole già formali. Tollens parte da argomenti in lingua comune,
le cui premesse vanno prima ricostruite.

## Ontologie e argomenti insieme

Un'ontologia definisce termini e fonti, e le relazioni fra loro. Un argomento li usa per arrivare a
una conclusione. Quella che segue è un'idea, non qualcosa di già costruito.

Prendiamo la riga A0149 di Tollens, [Hume su "è" e "deve"](../is-ought/README.it.md). Da due fatti,
che esiste un Dio e che un atto ha una certa caratteristica osservata, qualcuno conclude che l'atto
va compiuto. Lean mostra che i soli fatti non danno la conclusione. Essa segue quando si dichiara una
terza premessa, la premessa ponte: "se esiste un Dio, ogni atto con la caratteristica osservata va
compiuto".

| Parte dell'argomento | Un'ontologia potrebbe fornire | Che cosa resta un giudizio |
|---|---|---|
| La fonte | Autore, opera, paragrafo (Treatise 3.1.1.27) e il legame con la replica di Reid (A0150) | Se la versione formale è fedele al paragrafo |
| I termini | Un identificativo e una definizione per "atto", "caratteristica osservata", "deve" | Se l'autore usa la parola in quel senso |
| I due fatti | Le due affermazioni, ciascuna con la sua fonte | Se ciascuna affermazione è vera |
| Il ponte | Un'etichetta: premessa morale, ricostruita, non enunciata da alcuna fonte | Se accettarla |

Il [Catholic Semantic Canon](https://github.com/CatholicOS/ontology-semantic-canon) (Apache-2.0)
mostra come può presentarsi, in un campo preciso, la colonna di mezzo. Il suo README descrive
un'ontologia formale di Scrittura, Tradizione e Magistero, che registra i rapporti tra le fonti per
autorità, cronologia e peso teologico ("in terms of authority, chronology, and theological weight").
 Tollens non prende posizione sulla religione, e questa idea impegna soltanto noi.

Una parte della prima riga ora esiste, come dati ([`sources.json`](sources.json), [pagina](SOURCES.it.md)). L'idea viene da Open Ontologies e da
[CMDDR](https://github.com/CatholicOS/cmddr) (CC BY-NC-ND 4.0), che cura un identificativo per ogni documento del Magistero.
CMDDR registra anche l'autorità di documenti e passi; le nostre schede non danno un peso alle fonti. Non abbiamo copiato né codice né dati.

## Altri progetti

"Nessuna pubblicata" significa che nel repository non abbiamo trovato né un file di licenza né una
dichiarazione di licenza.

| Progetto | Che cosa fa | Rapporto con Tollens | Licenza |
|---|---|---|---|
| **Filosofia in Lean** | | | |
| [formal-logos](https://github.com/moritzbrantner/formal-logos) | Trasforma la letteratura filosofica in argomenti verificati, sulla tesi a favore del cattolicesimo e sulle sue alternative più forti | Anch'esso tiene distinte fonte, lettura e dimostrazione | nessuna pubblicata |
| [Lean-PHI](https://github.com/rravvenu-bot/Lean-PHI) | Ricostruisce brevi argomenti dai testi originali e cerca il primo passo non giustificato | Stessa domanda, con attenzione a chi appartiene l'inferenza che cade | nessuna pubblicata |
| [Formalizing Philosophical Texts](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public) | Collega passi di Spinoza, Hume e altri a formule e dimostrazioni | Ha diversi autori in comune con noi | nessuna pubblicata |
| [Eternal Recurrence](https://github.com/MARKUS-LEARNING/eternal-recurrence) | Studia un argomento di Nietzsche, con un modello per ogni premessa tolta | La nostra riga A0059 tratta lo stesso argomento | Apache-2.0 |
| [The Humean Pincer](https://github.com/omgagi/the-humean-pincer) | Mappa le vie d'uscita dall'argomento della contingenza e il costo di ciascuna | Vicino alle nostre righe A0070 e A0071 | MIT |
| [YangmingLean](https://github.com/xi-zhao/yangming-lean) | Formalizza Wang Yangming e classifica 4.096 combinazioni di tesi come coerenti o no | Stesso interesse per le tesi che possono stare insieme | Apache-2.0 |
| [Machine-Verified Ethics](https://github.com/ooMike1/etica-comprobable) | Espone l'etica a partire da cinque premesse dichiarate, in linguaggio semplice | Anche qui chi legge può indicare la premessa che rifiuta | Apache-2.0; testi CC BY 4.0 |
| **Mappe e ricostruzione degli argomenti** | | | |
| [Argdown](https://github.com/argdown/argdown) | Una sintassi semplice per gli argomenti, trasformata in mappa mentre si scrive | Mostra come gli argomenti si sostengono e si attaccano | MIT |
| [Argunauts](https://github.com/debatelab/argunauts-starter) | Agenti di IA mappano un testo, ne ricostruiscono gli argomenti e ne controllano la validità con il risolutore Z3 | Copre il percorso dal testo alle premesse | AGPL-3.0 |
| [Ipsissima](https://github.com/jgsw/ipsissima) | Apre mappe Argdown accanto ai passi da cui provengono | Mostra che cosa perde sostegno se un'affermazione è falsa | MIT; il suo server MCP GPL-3.0-or-later |
| **Strumenti di verifica** | | | |
| [lean-countermodel](https://github.com/exponentlabshq/lean-countermodel) | Il dimostratore Vampire trova un contromodello finito; Lean lo verifica | Provato per primo su Spinoza, che è anche fra i nostri classici | MIT |
| [Common Ground](https://github.com/ysmouhib/common-ground) | Controlla argomenti in logica del primo ordine e trova dove le posizioni sono in conflitto | Stesso interesse per il punto in cui le parti si dividono | MIT |
| [formal](https://github.com/yamafaktory/formal) | Verifica proprietà di programmi enunciate in Lean | Stessa avvertenza: la dimostrazione riguarda la versione formale | MIT |
| [Lean Init IDE](https://github.com/Qedium/lean-init-ide) | Esegue Lean dentro il browser | Un altro modo per verificare una riga senza installare Lean | Apache-2.0 o MulanPSL-2.0 |
| **Diritto, norme e scelta sociale** | | | |
| [LogiKEy](https://github.com/cbenzmueller/LogiKEy) | Traduce in Isabelle/HOL molte logiche, fra cui quelle dell'obbligo, per il ragionamento etico e giuridico | Tratta ciò che è dovuto come una logica; per noi è per lo più una premessa | nessuna pubblicata |
| [lean-us-law](https://github.com/lexifina/lean-us-law) | Codifica il diritto federale degli Stati Uniti e, in parte, quello di 27 Stati, ed elenca i difetti, segnalando quali sono dimostrati | La nostra [pagina sulle leggi sull'aborto](https://github.com/marcodelpin/tollens-debates/blob/HEAD/abortion/LAWS.it.md), in tollens-debates, confronta le leggi con i principi proclamati | CC0-1.0 |
| [EconCSLib](https://github.com/gametheoryinlean/EconCSLib) | Una libreria di teoria dei giochi e scelta sociale | Dimostra il teorema di Arrow per qualunque numero finito di votanti; la nostra riga A0100 ne ha due | Apache-2.0 |
| **L'argomento ontologico di Goedel** | | | |
| [C. Benzmueller, versione in Lean 4](https://arxiv.org/abs/2609.26806) | Porta in Lean 4 lo studio in Isabelle/HOL delle varianti di Goedel e di Scott | Copre più delle nostre righe A0028 e A0029, scritte in modo indipendente | articolo CC BY 4.0 |
| [B. Lindheim, mappa delle varianti](https://kodakodapa.github.io/autoresearch-findings/findings/ontological-variant-map.html) | Esamina ogni sottoinsieme degli assiomi di ciascuna variante | Colloca risultati come i nostri in una mappa completa | codice MIT, testi CC BY 4.0 |

## Che cosa non abbiamo trovato altrove

Sono risultati di ricerche, non pretese di primato. Le ricerche dell'8 dicembre 2026 hanno riguardato
arXiv, OpenAlex, GitHub e un motore di ricerca generale; PhilPapers non era leggibile. Il 23 dicembre 2026 abbiamo
ripetuto solo la prima, nella ricerca di GitHub sul codice Lean, e confrontato la terza con i progetti letti quel giorno. Non abbiamo trovato:

- una formalizzazione verificata a macchina del dibattito pubblico sull'aborto, con gli argomenti
  delle parti;
- un confronto fra le leggi sull'aborto di molti sistemi giuridici e i principi che ciascuno proclama;
- un file di controllo separato per ogni argomento di una raccolta, che non deve compilare quando una
  premessa è tolta o cambiata. I controlli negativi in sé non sono una novità: si veda la tabella qui sotto.

## Funzione per funzione

Un progetto in **grassetto** va più avanti di Tollens in quella funzione, e sta per primo. Dove
l'idea è loro la riga lo dice; non abbiamo copiato codice.
Il kernel è la piccola parte di un assistente di dimostrazione che controlla ogni dimostrazione.

| Funzione | Chi la svolge, e come | Tollens | Che cosa la nostra non fa |
|---|---|---|---|
| Inferenza verificata da un piccolo kernel | Tutti quelli sotto "Filosofia in Lean" e "Strumenti di verifica", con Lean; LogiKEy con Isabelle. Argunauts si affida al risolutore Z3 | sì, dal 9 dicembre 2026: `verify.sh`, [ADR 0002](adr/0002-verifier-scope.it.md) | Nulla qui verifica che la versione formale sia fedele al testo |
| Premesse dichiarate ed etichettate | **formal-logos** tiene fonte, passo, lettura ed enunciato in schede separate. Lean-PHI registra le premesse aggiunte a parte da quelle dell'autore | sì, dal 9 dicembre 2026: un'etichetta accanto a ogni premessa ([guida](METHOD.it.md), regola 2.2); un fatto registrato senza fonte abbassa la profondità della riga ([ADR 0008](adr/0008-depth-of-recorded-facts.it.md)) | Una premessa non ha una scheda propria condivisa fra argomenti |
| Controllo negativo per ogni argomento | Open Ontologies (certificati falsi), lean-countermodel e Common Ground hanno controlli, non uno per argomento. formal modifica il programma per mettere alla prova la proprietà | sì, dal 9 dicembre 2026: `tools/controls.tsv`, [ADR 0001](adr/0001-verifier-contract.it.md) | Mostra che la dimostrazione pubblicata usa una premessa, non che ogni dimostrazione debba usarla |
| Controllo degli assiomi | **Eternal Recurrence** pubblica anche gli assiomi di ogni dichiarazione. formal, formal-logos, Common Ground e Open Ontologies controllano i propri | sì, dal 22 dicembre 2026: [`tools/AxiomAudit.lean`](../tools/AxiomAudit.lean); l'idea viene da Open Ontologies | Nessun elenco pubblicato |
| Coerenza delle premesse, contromodelli | **lean-countermodel** cerca con il dimostratore Vampire, **Common Ground** nella logica del primo ordine con Z3, **LogiKEy** con Nitpick; Ipsissima ne offre uno per un passaggio formalizzato | in parte, dal 22 dicembre 2026: [`tools/Ablation.lean`](../tools/Ablation.lean), [ADR 0004](adr/0004-premise-ablation.it.md); idee da Open Ontologies, formal-logos, lean-countermodel e YangmingLean | Modelli con al massimo tre elementi per tipo; [molte premesse](PREMISES.it.md) restano fuori portata; i contromodelli degli snippet sono scritti a mano |
| Premesse provate una per una, combinazioni | **YangmingLean** decide tutte le 4.096 combinazioni delle sue tesi, **B. Lindheim** ogni sottoinsieme degli assiomi, **Common Ground** elenca gli insiemi minimi che danno una conclusione, **Eternal Recurrence** dimostra che cosa segue ancora senza ciascuna premessa; Argunauts e lean-countermodel provano quali premesse servono | in parte, dal 22 dicembre 2026: stesso strumento | Combinazioni solo dove le decide una dimostrazione o un modello già noto; le altre sono NOT STUDIED |
| Citazioni confrontate con le fonti | **Ipsissima** controlla parola per parola un'intera ricostruzione; **Common Ground** rifiuta una citazione che non è nel testo. Eternal Recurrence ha uno script lanciato a mano | in parte, dal 22 dicembre 2026: [`tools/quotes.py`](../tools/quotes.py), [ADR 0003](adr/0003-quotation-ledger.it.md); l'idea viene da questi tre. Dal 25 dicembre 2026 registra anche quale copia di una fonte è stata letta ([ADR 0010](adr/0010-source-copies.it.md)), da una proposta dell'autore di Open Ontologies | Quattro temi qui, nessuno in tollens-debates; il resto è controllato leggendo |
| Fonti come dati, identificativi dei documenti | **CMDDR** cura gli identificativi; **formal-logos** fissa l'edizione e il passo esatti | in parte, dal 23 dicembre 2026: [`tools/sources.py`](../tools/sources.py), [ADR 0005](adr/0005-sources-as-data.it.md) | Cinque temi qui, cinque in tollens-debates; il testo del passo non è conservato |
| Mappa degli argomenti | **Argdown** disegna sostegni e attacchi da un testo semplice, **Ipsissima** mette la mappa accanto alla fonte, **Argunauts** ne ricava una da un testo. Formalizing Philosophical Texts elenca quali dimostrazioni ne usano altre | sì, dal 23 dicembre 2026: [`tools/map.py`](../tools/map.py), [ADR 0007](adr/0007-debate-map.it.md), dai teoremi verificati; l'idea viene da Argdown | Finora hanno una mappa sette temi, uno qui e sei in tollens-debates; una mappa lunga è divisa per domanda; sostegni e attacchi sono disegnati solo se sono teoremi |
| Interruttori delle premesse | Rispondono nella pagina: **Eternal Recurrence** ([pagina guidata](https://markus-learning.github.io/eternal-recurrence/)), **YangmingLean** (esploratore), **Ipsissima** (supporre falsa un'affermazione), **Common Ground** (contestare una premessa), **formal-logos** ([esploratore](https://moritzbrantner.github.io/formal-logos/answers/): ammettere o negare proposizioni) | in parte, dal 23 dicembre 2026: tabelle già calcolate, stesso strumento; l'idea viene da Eternal Recurrence | Nulla su cui fare clic |
| Mappa nella sintassi di Argdown | **Ipsissima** la apre e la modifica; Argunauts la scrive | sì, dal 23 dicembre 2026: `map.argdown`, dallo stesso strumento | Solo esportazione: un file Argdown non può essere letto |
| Dal testo alle premesse, con un agente di IA | **Argunauts** ha una squadra di agenti, **Common Ground** un comando che interroga un modello linguistico. Ipsissima e Lean-PHI attrezzano l'assistente di chi legge | in parte, dal 10 dicembre 2026: una [guida](METHOD.it.md) per una persona o un agente | Nessun programma che lo faccia |
| Permesso, vietato, dovuto (logica deontica) | **LogiKEy** ha logiche standard, diadiche e input/output, con esempi giuridici. **formal-logos** ha l'obbligo condizionale in Lean. **lean-us-law** classifica ogni regola della legge per tipo (dovere, divieto, permesso e altri), con le parole esatte | in parte, dal 9 dicembre 2026: la logica deontica standard in [`Proofs/Core/Deontic.lean`](../Proofs/Core/Deontic.lean) | Nessun obbligo condizionale, nessun dovere che nasce da una violazione; quasi tutte le righe usano "permesso" come semplice predicato |
| Ontologie | **Open Ontologies** ragiona su di esse, **Catholic Semantic Canon** ne è una | no | Nessuna ontologia dei termini, niente OWL o RDF |
| Editor, disegno mentre si scrive | **Argdown** (pagina di prova e VS Code), **Ipsissima** (editor di mappe), **Lean Init IDE** (Lean, con gli obiettivi accanto) | no | Pagine e mappe sono file prodotti da un programma |
| Lean nel browser, senza server | **Lean Init IDE** lo esegue sul dispositivo di chi legge | no | Una riga si può incollare in https://live.lean-lang.org, che la invia a un server; per l'intera libreria serve Lean installato |
| Seconda formalizzazione in un altro dimostratore | **Open Ontologies** ha il suo verificatore di regole anche in Isabelle e Rocq; **C. Benzmueller** porta in Lean uno studio in Isabelle | no | Quattro verificatori esterni ripercorrono le nostre dimostrazioni a ogni push ([ADR 0001](adr/0001-verifier-contract.it.md)): mette alla prova il kernel, non le nostre definizioni |
| Di chi è il passo che cade | **Lean-PHI** cerca il primo passo non giustificato e chiede se lo compie l'autore o qualcuno che l'autore respinge | in parte, dal 24 dicembre 2026: per ogni riga che si apre con INVALID una tabella dà il brano e dice se il testo compie il passo, segnala la lacuna o non enuncia il passo in questa forma ([ADR 0009](adr/0009-whose-step.it.md), [pagina](STEPS.it.md)) | Gli altri teoremi INVALID sono contati, non hanno ancora una risposta. La risposta la dà una persona, e un programma ne controlla solo la forma |
| Motore per una raccolta propria | **Open Ontologies**, **Argdown**, **Common Ground**, **Ipsissima** e **formal** sono strumenti installabili, **Argunauts** è un repository modello | sì, dal 23 dicembre 2026: una dipendenza Lake, [ADR 0006](adr/0006-two-repositories.it.md) | Richiede Lean e un po' di lavoro a mano; non conosciamo altri utenti oltre a tollens-debates |
| Lingue delle pagine | **Machine-Verified Ethics** ha il README in 15 lingue; Open Ontologies in tre. Lean Init IDE, Lean-PHI e Formalizing Philosophical Texts hanno cinese e inglese | sì, dal 9 dicembre 2026: ogni pagina in inglese e in italiano | I commenti nei file Lean sono solo in inglese |
| Revisione di esperti umani | **LogiKEy** poggia su articoli in riviste scientifiche. lean-countermodel pubblica una revisione e dice che l'ha scritta un'IA | no | Nessuno finora |
