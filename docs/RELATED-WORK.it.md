[English](RELATED-WORK.md) | **Italiano**

# Lavori affini - progetti vicini a Tollens

Tollens controlla gli argomenti con l'assistente di dimostrazione Lean: le premesse sono dichiarate e
Lean dice se la conclusione ne segue. Questa pagina descrive i progetti che fanno qualcosa di simile,
per chi costruisce ontologie, studia filosofia o scrive software.

Data della lettura: 22 dicembre 2026. Di ogni progetto abbiamo letto il README e i file su cui
poggiano le nostre frasi; dei due lavori su Goedel, il riassunto e la sintesi dell'autore. Non ne
abbiamo eseguito nessuno. Se una riga è sbagliata o superata, aprite una issue. Le righe "nostre" sono quelle di
questo repository e di [tollens-debates](https://github.com/marcodelpin/tollens-debates), che contiene i dibattiti pubblici controversi.

## Open Ontologies

[Open Ontologies](https://github.com/fabio-rovai/open-ontologies) (F. Rovai, MIT) è un motore per
ontologie in OWL e RDFS. Ricava conseguenze, verifica i dati rispetto a vincoli SHACL e mostra gli
effetti di una modifica prima che venga applicata.

Il motore non chiede di essere creduto. Le derivazioni del suo ragionatore a regole
possono essere scritte in un file, il certificato, che indica la regola e le premesse di ogni passo. Il
progetto stesso dice quali risultati non hanno un certificato, come le risposte di
insoddisfacibilità del suo ragionatore a tableau. Un verificatore separato, scritto in
Lean, legge il certificato e lo rifiuta se un passo è sbagliato.

| Domanda | Che cosa dice il progetto |
|---|---|
| Che cosa garantisce un certificato accettato? | Con le regole predefinite, ogni conclusione è vera in ogni modello delle triple asserite: ne segue logicamente |
| Dice che le triple sono vere? | No: certifica l'inferenza e mai le premesse ("certifies the inference and never the premises") |
| E se le regole le fornisce l'utente? | Il verdetto cambia da `entailed` a `entailed_under_supplied_rules`: le regole sono assunte, non controllate ("the rules themselves are assumed, not checked") |

Tollens traccia lo stesso confine fra "ne segue" e "è vero". La differenza sta nel punto di partenza.
Open Ontologies parte da dati e regole già formali. Tollens parte da argomenti in lingua comune: le
loro premesse vanno prima ricostruite, e Lean non può dire se la ricostruzione è fedele al testo.

Dopo la lettura di questo progetto Tollens ne ha ripreso due pratiche:

- **Il controllo degli assiomi su tutta la libreria**, in uso dal 22 dicembre 2026.
  [`tools/AxiomAudit.lean`](../tools/AxiomAudit.lean) verifica su quali assiomi poggia ogni
  dimostrazione della libreria, comprese quelle che nessuna pagina cita.
- **La coerenza delle premesse**, in uso dal 22 dicembre 2026. Là è una dimostrazione che la semantica del
  verificatore ha modelli; qui riguarda le premesse di ogni argomento. Da premesse che si contraddicono segue
  qualunque cosa. [`tools/Ablation.lean`](../tools/Ablation.lean) cerca un modello in cui
  tutte le premesse di un teorema valgano; [il rapporto](PREMISES.it.md) conta i teoremi per cui non lo ha
  trovato, e [`tools/ablation-report.tsv`](../tools/ablation-report.tsv) li elenca.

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
| I due fatti | L'affermazione che esiste un Dio e quella che un dato atto ha la caratteristica, ciascuna con la sua fonte | Se ciascuna affermazione è vera |
| Il ponte | Un'etichetta: premessa morale, ricostruita, non enunciata da alcuna fonte | Se accettarla |

Il [Catholic Semantic Canon](https://github.com/CatholicOS/ontology-semantic-canon) (Apache-2.0)
mostra come può presentarsi, in un campo preciso, la colonna di mezzo. Il suo README descrive
un'ontologia formale di Scrittura, Tradizione e Magistero, che registra i rapporti tra le fonti per
autorità, cronologia e peso teologico ("in terms of authority, chronology, and theological weight").
Un argomento che cita una di quelle fonti potrebbe rimandare alla sua voce nell'ontologia, se c'è, e chi legge
vedrebbe quali premesse poggiano su quale documento. Se una premessa sia vera resterebbe fuori dalla
dimostrazione. Tollens non prende posizione sulla religione, e questa idea impegna soltanto noi.

Una parte della prima riga ora esiste. [`sources.json`](sources.json) registra, per cinque temi qui e tre in tollens-debates, da quale documento e da
quale passo viene ogni premessa ([pagina](SOURCES.it.md)). L'idea viene da due progetti; non abbiamo copiato né codice né
dati:

- **Open Ontologies** ha mostrato che conviene conservare affermazioni di questo tipo come dati che un programma può
  interrogare.
- **[CMDDR](https://github.com/CatholicOS/cmddr)** (CC BY-NC-ND 4.0) cura un identificativo per ogni documento del
  Magistero, e indica un passo con l'identificativo del documento e la sezione o il paragrafo. Ne abbiamo letto il README
  il 23 dicembre 2026. Registra anche l'autorità di documenti e passi; le nostre schede non danno un peso alle fonti.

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
| [lean-countermodel](https://github.com/exponentlabshq/lean-countermodel) | Il dimostratore Vampire trova un contromodello finito; Lean lo verifica | Ci ha dato l'idea di cercare i contromodelli con una macchina; il nostro strumento non usa dimostratori esterni | MIT |
| [Common Ground](https://github.com/ysmouhib/common-ground) | Controlla argomenti in logica del primo ordine e trova dove le posizioni sono in conflitto | Stesso interesse per il punto in cui le parti si dividono | MIT |
| [formal](https://github.com/yamafaktory/formal) | Verifica proprietà di programmi enunciate in Lean | Stessa avvertenza: la dimostrazione riguarda la versione formale | MIT |
| [Lean Init IDE](https://github.com/Qedium/lean-init-ide) | Esegue Lean dentro il browser | Un altro modo per verificare una riga senza installare Lean | Apache-2.0 o MulanPSL-2.0 |
| **Diritto e scelta sociale** | | | |
| [lean-us-law](https://github.com/lexifina/lean-us-law) | Codifica il diritto federale degli Stati Uniti ed elenca i difetti, segnalando quali sono dimostrati | La nostra [pagina sulle leggi sull'aborto](https://github.com/marcodelpin/tollens-debates/blob/HEAD/abortion/LAWS.it.md), in tollens-debates, confronta le leggi con i principi proclamati | CC0-1.0 |
| [EconCSLib](https://github.com/gametheoryinlean/EconCSLib) | Una libreria di teoria dei giochi e scelta sociale | Dimostra il teorema di Arrow per qualunque numero finito di votanti; la nostra riga A0100 ne ha due | Apache-2.0 |
| **L'argomento ontologico di Goedel** | | | |
| [C. Benzmueller, versione in Lean 4](https://arxiv.org/abs/2609.26806) | Porta in Lean 4 lo studio in Isabelle/HOL delle varianti di Goedel e di Scott | Copre più delle nostre righe A0028 e A0029, scritte in modo indipendente | articolo CC BY 4.0 |
| [B. Lindheim, mappa delle varianti](https://kodakodapa.github.io/autoresearch-findings/findings/ontological-variant-map.html) | Esamina ogni sottoinsieme degli assiomi di ciascuna variante | Colloca risultati come i nostri in una mappa completa | codice MIT, testi CC BY 4.0 |

## Che cosa non abbiamo trovato altrove

Sono risultati di ricerche, non pretese di primato. Le ricerche dell'8 dicembre 2026 hanno riguardato
arXiv, OpenAlex, GitHub e un motore di ricerca generale; PhilPapers non era leggibile. Non abbiamo
trovato:

- una formalizzazione verificata a macchina del dibattito pubblico sull'aborto, con gli argomenti
  delle parti;
- un confronto fra le leggi sull'aborto di molti sistemi giuridici e i principi che ciascuno proclama;
- un file di controllo separato per ogni argomento di una raccolta, che non deve compilare quando una
  premessa è tolta o cambiata. I controlli negativi in sé non sono una novità: li hanno Open
  Ontologies, Common Ground e lean-countermodel.

## Che cosa fanno altri progetti e Tollens no

- **Contromodelli nel caso generale**: lean-countermodel usa il dimostratore Vampire, Common Ground lavora nella logica
  del primo ordine. I contromodelli dei nostri snippet sono scritti a mano. Un nostro strumento,
  [`tools/Ablation.lean`](../tools/Ablation.lean), ne cerca di piccoli in Lean senza librerie e toglie una premessa per
  volta; l'idea viene da [formal-logos](https://github.com/moritzbrantner/formal-logos), lean-countermodel e YangmingLean, il codice è nostro.
- **Citazioni controllate a macchina**: Eternal Recurrence ha uno script, lanciato a mano, che confronta le sue citazioni
  tedesche con l'edizione critica; Common Ground e Ipsissima confrontano le citazioni con il testo
  della fonte. L'idea del nostro controllo viene da loro (`tools/quotes.py`, scritto da capo): copre quattro
  temi; negli altri le citazioni sono controllate leggendo.
- **Mappe degli argomenti**: Argdown, Ipsissima, Argunauts. Un nostro strumento, [`tools/map.py`](../tools/map.py), disegna la mappa di
  un dibattito dai teoremi verificati e la esporta nella sintassi di Argdown ([ADR 0007](adr/0007-debate-map.it.md)). L'idea della mappa
  viene da Argdown. L'idea di mettere da parte una premessa per vedere che cosa segue ancora viene dagli interruttori della
  [pagina guidata](https://markus-learning.github.io/eternal-recurrence/) di Eternal Recurrence. Non abbiamo copiato codice. I loro
  interruttori rispondono nella pagina a ogni clic; i nostri sono tabelle, con le risposte già calcolate.
- **Lean nel browser, sul dispositivo di chi legge**: Lean Init IDE, senza inviare il codice a un server. Una singola riga di Tollens
  si può incollare in https://live.lean-lang.org; per verificare l'intera libreria serve Lean.
- **Una seconda formalizzazione**: Open Ontologies ha formalizzazioni parallele in Isabelle e Rocq. Tollens
  ne ha una, in Lean; prima di una pubblicazione quattro verificatori esterni ne ripercorrono le
  dimostrazioni ([come](adr/0001-verifier-contract.it.md)), come fa formal con un kernel indipendente.
