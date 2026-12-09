[English](README.md) | **Italiano**

# Aborto - posizioni, argomentazioni e ordinamenti giuridici

Stato dell'analisi: profondità 2: 3 righe, 1: 24 (criteri soddisfatti singolarmente, su 27 righe: fonte per ogni premessa 3, obiezioni e repliche 2, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean verifica che ogni conclusione SEGUA dalle sue
premesse; non può verificare se una premessa è vera. Le premesse biologiche vengono dalla biologia e
dall'embriologia di riferimento, le premesse morali dall'argomentazione: entrambe sono dichiarate
esplicitamente in ogni teorema, così un disaccordo deve nominare la premessa che respinge.

Tabella riassuntiva delle posizioni e dei verdetti: `abortion/POSITIONS.md`. Ordinamenti giuridici (31 righe, ciascuna verificata rispetto ai propri testi; 3 CONDITIONAL, 8 CS1, 4 T5, 8 TENSION, 4 C3, 10 COHERENT, con sovrapposizioni; stato della fonte primaria per ogni riga nel registro): `abortion/LAWS.md`, teoremi in `Proofs/Abortion/Laws.lean`.

## Fase 1 - termini e fatti (nessun giudizio morale)

- `Proofs/Abortion/Definitions.lean` - definizione neutra di omicidio (l'uccisione di un essere umano;
  se sia giustificata è una questione separata), il criterio dell'organismo per un essere umano, e i
  teoremi di confine: per una proprietà decidibile sì/no degli istanti di tempo che è falsa
  all'istante 0 e vera a un certo istante n, un istante k < n ha la proprietà falsa in k e vera in
  k + 1 (C1 dimostra l'esistenza di un tale istante, non che sia il primo); la transizione è unica
  quando la proprietà non si spegne; e sotto la premessa biologica "l'organismo ha cominciato a
  esistere in t esattamente quando t è uguale o successivo alla fecondazione" (C3; la premessa dice
  "ha cominciato a esistere", non limita la durata della vita né afferma che l'organismo sia vivo in
  ogni istante successivo) la transizione è la fecondazione.
- `Proofs/Abortion/Twinning.lean` - gemellazione e conteggio delle vittime: un atto che uccide ogni
  essere esistente nel suo dominio uccide l'embrione (T1, almeno una vittima); prima della divisione,
  un gemello che comincia a esistere alla divisione non viene ucciso (T2); se vengono uccisi due
  esseri distinti, le vittime sono almeno due (T3, un limite inferiore: nessuna premessa sul momento
  della divisione e nessun limite superiore); contare il futuro gemello prima della divisione è
  incoerente (T4).
- `Proofs/Abortion/NotYetHuman.lean` - "non è omicidio perché manca delle proprietà di un essere umano completo": falso sotto la definizione biologica, valido solo sotto una definizione che vi incorpora la proprietà (un giudizio di valore), incoerente come biologia, un'equivocazione quando scivola da un significato all'altro, e dimostra troppo (un bambino).
- `Proofs/Abortion/Phase1Errors.lean` - errori su fatti e termini commessi da entrambe le parti ("solo
  un grumo di cellule", "parte del suo corpo", "vita potenziale", "la vita comincia alla nascita",
  "parassita"; "la vita comincia al concepimento", "DNA unico", "unione dei gameti") e la conclusione
  della fase 1.

## Fase 2 - uccidere è giustificato?

- `Proofs/Abortion/Abortion.lean` - le argomentazioni a favore e contro (visione della sostanza, futuro
  come il nostro, potenzialità, continuità, precauzione, responsabilità; criteri di personalità,
  autonomia corporea, parità con la donazione di organi, riduzione del danno), argomentazioni non
  valide da entrambe le parti, posizioni incoerenti, e una posizione coerente riparata mostrata da un
  modello.

- `Proofs/Abortion/Phase2Criteria.lean` - "manca di P, quindi ucciderlo è giustificato": ogni criterio occorrente fallisce sugli esseri umani nati che mancano di P (casi marginali); la replica della capacità sviluppata sopravvive ad alcuni di essi e fallisce su altri; una soglia su una proprietà graduata pone il confine dove lo pone il numero scelto; la visione della capacità radicale risponde a entrambe le obiezioni date le sue premesse (ogni caso marginale è un organismo umano; il suo confine è la fecondazione, Definitions.C3), e i suoi costi sono in Phase2Remaining (BC1, NL1, IVF1).

- `Proofs/Abortion/Phase2Arbitrariness.lean` - un criterio non giustificato non sostiene nulla, ma non sostenuto non vuol dire falso; l'arbitrarietà morde solo vicino alla linea (i casi chiari cadono dalla stessa parte di ogni soglia ragionevole); il movente di chi sostiene un'affermazione non ne decide la verità; impunito o conveniente non vuol dire lecito (il furto).
- `Proofs/Abortion/Phase2Gradualism.lean` - uno status che cresce per gradi: se cresce strettamente per ogni coppia di età, incoerente con un pari status di neonato e adulto (G1); con un taglio alla nascita, incoerente con uno status che dipende dal solo sviluppo (G2). Queste non sono le sole possibilità: uno status che cresce e poi si ferma prima della nascita (per esempio min(day, N)) sfugge sia a G1 sia a G2 (vedere la riga A0012).

- `Proofs/Abortion/Phase2Thomson.lean` - il violinista: un torto precedente non autorizza nulla (ma Thomson non argomenta così); i danni si sommano; un danno maggiore per evitarne uno minore contro il rifiuto di un rene; il caso di stupro contro il caso consensuale (responsabilità, prevedibilità); uccidere contro lasciar morire, dove decide il metodo di ciascun aborto.

- `Proofs/Abortion/Phase2Rights.lean` - diritto contro scusante: nessun diritto morale senza liceità; la catena dalla fase 1 a "nessun diritto"; sbagliato ma non punito è coerente; non punibile non è un diritto; un diritto giuridico non è liceità morale a meno che lo Stato debba proteggere ogni vita innocente; "in nessun caso" contro la legittima difesa quando la vita della madre è in pericolo.

- `Proofs/Abortion/Phase2AdHoc.lean` - "ha avuto coscienza" è un escamotage? Qualunque insieme di verdetti può essere adattato da qualche criterio, quindi l'adattamento non è prova per nessuna delle due parti; da una direzione del criterio dell'aver avuto coscienza (il diritto alla vita richiede di essere stati coscienti) segue che chi non è mai stato cosciente non ha il diritto, e quella premessa non dice che lo abbia chiunque sia stato cosciente (F2); un confine non fissato da un fatto rende un criterio non sostenuto, non falso.

- `Proofs/Abortion/Phase2Equality.lean` - uguaglianza davanti alla legge: l'uguaglianza proclamata più un'esclusione è incoerente; l'esclusione da sola non lo è; l'uguaglianza promessa alle persone non protegge nessuno che sia dichiarato non-persona (un enunciato su due predicati, persona ed essere umano: ogni argomento che agisce sulla definizione di persona ha questa forma, qualunque criterio usi, e il teorema non dice nulla su quale criterio, se ce n'è uno, sia giustificato); l'uguaglianza promessa a ogni essere umano protegge l'embrione.

- `Proofs/Abortion/Phase2Remaining.lean` - i due criteri superstiti confrontati caso per caso (calcolato); grave danno alla salute senza pericolo per la vita (sotto la norma della sola vita); anomalia fetale letale; la clinica in fiamme, la perdita naturale di embrioni, la FIVET; selezione del sesso, vita difficile, ragione pubblica; il feticidio è fuori da Thomson nei suoi stessi termini.

- `Proofs/Abortion/Phase2UniversalRights.lean` - critica interna a partire da premesse che una posizione stessa accetta (qui, i testi sui diritti umani): l'universalità esclude eccezioni nominate ma non criteri; "ogni essere umano ha il diritto inerente alla vita" più la fase 1 contraddice "il feto non ha diritto"; la lettura dei testi riferita ai nati contraddice la loro stessa parola "inerente" sotto una premessa aggiunta e contestata (U4: un essere sviluppato almeno quanto uno che ha il diritto alla vita lo ha anch'esso; la parola "inerente" non enuncia di per sé questa regola, e il Comitato per i diritti umani dell'ONU, Commento generale 36 sull'articolo 6, paragrafo 8, tratta l'aborto sotto l'articolo 6 dal lato della donna incinta: gli Stati possono regolarlo ma devono assicurare un accesso sicuro, legale ed effettivo quando la sua vita o la sua salute è a rischio, o la gravidanza deriva da stupro o incesto o non è vitale); quale via d'uscita resta e il suo prezzo.

- `Proofs/Abortion/Phase2Additional.lean` - argomentazioni trovate dalla ricerca sistematica nella letteratura: argomento della menomazione, principio del futuro effettivo, contrattualismo, doppio effetto contro la norma qualificata sulla craniotomia, scelta, il feto come paziente, uguaglianza tra i sessi, coscienza, etica coerente della vita.

## Appendice - non fa parte dell'argomentazione

- `Proofs/Abortion/CaseStudyItaly.lean` - un ordinamento giuridico verificato quanto alla coerenza con sé stesso (legge 194, Corte cost. 27/1975). L'argomentazione poggia solo su fatti e su premesse morali dichiarate: una legge cambia a un confine, un fatto no.
