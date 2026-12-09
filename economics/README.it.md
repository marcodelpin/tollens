[English](README.md) | **Italiano**

# Economia e politica

Stato dell'analisi: profondità 1: 13 righe (criteri soddisfatti singolarmente, su 13 righe: fonte per ogni premessa 0, obiezioni e repliche 13, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository.

Un terzo dominio, economia e politica, comincia con l'UE e l'euro (`Proofs/Economics/`, A0087-A0099): le
tesi di un blog critico verso l'euro (`economics/GOOFYNOMICS.md`, E1-E15), la difesa pubblicata
dell'euro che risponde a esse (`economics/PRO-EURO.md`, C1-C15), e argomentazioni a livello UE
appaiate in `economics/PRO-EURO.md` (C16-C20 contro E16-E20: E16-E18 dallo stesso blog, E19-E20 da
altri critici), con le loro premesse empiriche contestate messe a confronto (`economics/COMPARISON.md`). Lean formalizza le coppie in cui la logica può dire

Tema 1, l'UE e l'euro: `Proofs/Economics/Euro.lean`, un id per ogni coppia formata da una tesi E e
dalla sua risposta C. Il nucleo di Lean 4 non ha i numeri reali: le quantità sono numeri interi su una
scala dichiarata (moltiplicatori ed elasticità in centesimi, variazioni in punti o decimi di punto), i
rapporti sono confrontati per moltiplicazione incrociata, e A0088 è dimostrato per qualunque tipo che
soddisfi un breve elenco di leggi algebriche dichiarate come ipotesi esplicite (si mostra che gli
interi le soddisfano). I numeri segnati come "illustrativi" in un modello non sono dati. I verdetti
dicono che cosa segue da quali premesse, mai quale parte ha ragione.

| id | coppia | verdetti | premessa che decide |
|----|------|----------|----------------------|
| A0087 (era X1) | E7 / C7, rapporto debito/PIL dopo un taglio della spesa | VALID: il rapporto sale esattamente quando moltiplicatore x rapporto debito/PIL > 1; la lettura di E7 (m = 1, debito sopra il PIL) e quella di C7 (m <= 0) ciascuna VALID; CONSISTENT: moltiplicatore dipendente dallo stato dell'economia | il valore del moltiplicatore (R9 di `COMPARISON.md`), non l'algebra |
| A0088 (era X2) | E13 / C13, Tinbergen | VALID: un solo strumento non può raggiungere ogni coppia di obiettivi (qualunque scalare senza divisori dello zero); VALID: la coppia collineare di E13 (ogni strumento sposta prodotto e saldo di quantità uguali e opposte, quindi gli obiettivi sommano sempre a zero) manca (1, 1), una proprietà di questa coppia, non della collinearità (le colonne (1, 1) e (2, 2) lo raggiungono); CONSISTENT: i due strumenti indipendenti di C13 raggiungono ogni obiettivo | se il secondo strumento è indipendente dal primo (rango) |
| A0089 (era X3) | E5 / C5, canali di aggiustamento | VALID: cambio fisso + due canali + Phillips + un guadagno di competitività positivo => disoccupazione sopra il tasso naturale; INVALID senza esaustività (controesempio della produttività); di nuovo VALID con "la produttività cresce solo con l'espulsione di manodopera" e un guadagno positivo | esaustività dei due canali |
| A0090 (era X4) | E11 / C11, Marshall-Lerner | VALID al primo ordine con prezzi di offerta fissi: con un commercio iniziale in pareggio, la variazione linearizzata del saldo dopo una svalutazione è positiva se e solo se la somma delle elasticità supera 1; E11 P2 (Grecia, 1,1) la soddisfa; INVALID senza commercio in pareggio | i valori delle elasticità (R13); entrambe le parti accettano la condizione |
| A0091 (era X5) | E9 / C9, trasmissione ai prezzi | VALID: un solo episodio (1992-93, inflazione osservata del 4% a fronte di un deprezzamento del 20%) confuta l'affermazione universale "svalutazione = pari inflazione osservata" (non un coefficiente causale di trasmissione, che richiederebbe il percorso controfattuale dei prezzi); VALID: trasmissione storica parziale => parziale dopo l'uscita, con invarianza; INVALID senza di essa | se il regime monetario cambia la trasmissione (C9 lo nega) |
| A0092 (era X6) | E2 / C2, debito estero privato | VALID come disuguaglianza di contributi: debito pubblico stabile => la variazione del debito estero privato è almeno pari alla variazione del debito estero totale (non presuppone che il debito estero sia cresciuto), con il ponte "nessuno spostamento del debito pubblico verso detentori esteri"; INVALID senza di esso; CONSISTENT: modello congiunto delle premesse di entrambe le parti (Spagna) | il ponte, lasciato implicito da E2 |
| A0093 (era X7) | E1 / C1, AVO (area valutaria ottimale) ed endogeneità | VALID: unione, nessuna mobilità, nessun trasferimento, shock asimmetrico, con la premessa di assorbimento `Absorbs` (lo shock è assorbito attraverso qualche canale, e solo attraverso uno che esiste) e la premessa di esaustività `four_channels` (nessun canale oltre a mobilità, trasferimenti, salari e cambio) => aggiustamento attraverso i salari; VALID: l'endogeneità di C1 letta come un'ipotesi in due parti (integrazione => sincronizzazione, sincronizzazione => nessuno shock asimmetrico), con l'integrazione effettivamente avvenuta => nessuno shock asimmetrico, una premessa più forte della correlazione enunciata da C1 P1; INVALID senza lo shock; CONSISTENT: un'unione con un ammortizzatore degli shock | se l'integrazione commerciale accresce la sincronizzazione (E1 P4 contro C1 P1) |
| A0094 (era X8) | E6 / C6, chi si aggiusta | VALID: in un'area chiusa la periferia non può aggiustarsi se non lo fa il centro; INVALID senza chiusura; calcolato: le soglie asimmetriche del quadro di valutazione (C6 P3) | chiusura dell'area; entrambe le parti accettano l'identità |
| A0095 (era X9) | E8 / C8, che cosa significa "sostenibile" | VALID: la lettura di C8 (il prestatore di ultima istanza elimina la corsa che si autoavvera) e quella di E8 (il prestatore di ultima istanza lascia lo squilibrio reale dov'era), ciascuna sotto la sua premessa; CONSISTENT: modello congiunto, sostenibile nel senso di C8 e non in quello di E8; INVALID senza la premessa dello squilibrio non spostato | quale senso di "sostenibile" (liquidità o squilibrio reale); poi se il prestatore di ultima istanza sposta lo squilibrio |
| A0096 (era X10) | E10 / C10, salari reali dopo una svalutazione | VALID: un solo decennio (gli anni '70) confuta "l'inflazione taglia i salari reali", un solo episodio (1992) confuta il taglio uno a uno; VALID: C10 con un percorso di riferimento piatto; CONSISTENT: modello congiunto sul 1992; INVALID: la variazione osservata non decide lo scarto dal percorso di riferimento | il percorso controfattuale, che nessuna delle due parti misura (R12) |
| A0097 (era X11) | E16 / C20, l'Italia e il bilancio UE | CONSISTENT: contributore netto (97 o 64 miliardi) pur ricevendo un piano da 194,4 miliardi; VALID: contando i prestiti, contributore netto se e solo se prestiti < saldo; calcolato, come esercizio contabile ipotetico (un saldo 2000-2022 contro l'intera dotazione 2021-2026, periodi diversi): la regola dei prestiti inverte il segno, la regola delle sovvenzioni no | DEFINIZIONE: se i prestiti (da rimborsare) contano come entrate (R18) |
| A0098 (era X12) | E17 / C16, il mercato unico in una recessione | VALID: partner che tagliano la domanda interna, con la loro quota di importazioni fissa e positiva => le esportazioni intra-UE calano; INVALID senza il taglio; CONSISTENT: il guadagno di livello (8%, C16) vale mentre le esportazioni intra-UE calano | se i partner rispondono tagliando la domanda (C6 P4, un punto di accordo); livello e flusso sono quantità diverse (R19) |
| A0099 (era X13) | E18 / C19, il ruolo internazionale dell'euro | CONSISTENT: seconda valuta più scambiata e quota di riserva in calo; INVALID: il rango non decide la quota di riserva; INVALID: più indipendenza non dà necessariamente più sovranità (il "not necessarily" di C19) | quantità diverse (R20); per la sovranità, il legame empirico tra strumenti ed esiti |

Non ancora formalizzati (elencati con la ragione sul sito): E3, E4, E12, E14, E15, E19, E20 e C3, C4,
C12, C14, C15, C17, C18; inoltre E6 P3 (una regola di risposta dinamica) e le inferenze di politica di
E2 e C2. Per ciascuno di essi la logica può comunque dire quali passaggi seguono e quale premessa
decide; la verità della premessa decisiva (un dato, una previsione o un principio di valore) resta
fuori dalla logica.
