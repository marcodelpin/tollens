[English](POSITIONS.md) | **Italiano**

# Posizioni e loro verdetti

Ogni riga è una POSIZIONE (un insieme di affermazioni che qualcuno sostiene insieme), con il suo
verdetto verificato a macchina e i teoremi che lo stabiliscono. CONSISTENT significa che esiste un
modello in cui tutte le sue affermazioni valgono; non dice nulla sulla verità delle affermazioni.
INCONSISTENT significa che le affermazioni implicano il falso. CONDITIONAL significa che le premesse
nominate implicano il falso e che non viene fornito alcun modello congiunto della posizione intera.

| # | Posizione | Verdetto | Teoremi | Prezzo o condizione |
|---|---|---|---|---|
| A0001 (era L1) | Capacità radicale; uccidere un innocente solo per salvare una vita; dopo uno stupro: sbagliato ma scusato | CONSISTENT per le affermazioni sugli atti (norma, permesso di salvare una vita, caso di stupro, nessun diritto dove non è lecito), mostrato da un modello; la capacità radicale non è in quel modello, quindi il verdetto non la copre (M5 ed EQ4 sono passi VALID separati) | L1_qualified_norm_position_model, DR8, M5, EQ4 | rispondere a BC1, NL1; respingere IVF1; il modello copre atti, permesso, necessità e punizione, non la capacità radicale in sé; la premessa sul metodo è mostrata solo per il feticidio (ME1), e che il feticidio assicuri la morte è una premessa clinica presa dall'esterno (`ensures`) |
| A0002 (era L2) | Divieto assoluto, nessuna eccezione nemmeno per la vita della madre | CONDITIONAL: INCONSISTENT quando si aggiungono insieme due premesse, la legittima difesa è una giustificazione piena e l'aborto che salva la vita conta come legittima difesa contro una minaccia innocente (DR7); non viene fornito alcun modello congiunto del solo divieto | DR7 | togliendo una qualsiasi delle due premesse aggiunte la contraddizione di DR7 cade |
| A0003 (era L3) | Divieto assoluto più un'eccezione per lo stupro come permesso | INCONSISTENT | C1 | riparata da una regola di consenso al rischio: repairedPositionModel |
| A0004 (era L4) | Capacità radicale più una FIVET che scarta embrioni | INCONSISTENT con tre premesse: un divieto categorico di uccidere innocenti, il permesso di scartare gli embrioni soprannumerari e la premessa che scartarli uccide un innocente (IVF1) | IVF1 | la capacità radicale entra solo attraverso la premessa che scartare uccide un innocente (`kills`); non è di per sé una premessa di IVF1 |
| A0005 (era L5) | Argomenti: "la vita comincia al concepimento" (letterale), "DNA unico", "unione dei gameti", "se tua madre ti avesse abortito" | INCONSISTENT così come formulati (A8 solo insieme alla premessa che la contraccezione è lecita) | E6, E7, E8, A8 | E6b enuncia la forma più ristretta "la vita di questo organismo comincia alla fecondazione"; così come è codificata, la sua premessa sull'esistenza non ha fine, quindi la sua conclusione dice anche che l'organismo è vivo in ogni istante successivo: l'affermazione è solo l'inizio (non vivo prima della fecondazione, vivo da essa) |
| A0006 (era C1) | "Non è un essere umano", "grumo di cellule", "parte del suo corpo", "vita potenziale", "parassita" | INCONSISTENT con i fatti della fase 1 | E1-E5, N2, N4 | |
| A0007 (era C2) | Manca ORA di una proprietà (coscienza, battito cardiaco, vitalità) | INCONSISTENT | M1 | per ogni proprietà P, dato un essere umano nato che ora manca di P e ha il diritto alla vita |
| A0008 (era C3) | Razionalità o autocoscienza sviluppate (Warren, Tooley) | INCONSISTENT con la protezione dei neonati | M3, B1b, L1 | |
| A0009 (era C4) | Ha AVUTO coscienza (McMahan, Boonin) | CONSISTENT | M2, L2, U5 | i nati mai coscienti restano senza protezione (F2); confine a soglia (M4); contraddice ICCPR 6.1 (Patto internazionale sui diritti civili e politici) letto alla lettera (U2) |
| A0010 (era C5) | La nascita come linea | INCONSISTENT con uno status intrinseco o "inerente" | G2, U4 | U4 aggiunge una premessa contestata: un essere sviluppato almeno quanto uno che ha il diritto lo ha anch'esso |
| A0011 (era C6) | La vitalità come linea | INCONSISTENT con uno status intrinseco | Abortion.C3 | |
| A0012 (era C7) | Gradualismo | CONDITIONAL: se lo status cresce strettamente per ogni coppia di età, INCONSISTENT con un pari status di neonato e adulto (G1); un taglio alla nascita è INCONSISTENT con uno status intrinseco (G2) | G1, G2, G3 | non viene fornito alcun modello congiunto; uno status che cresce e poi si ferma prima della nascita (per esempio min(day, N)) sfugge sia a G1 sia a G2 |
| A0013 (era C8) | Autonomia corporea (Thomson), caso di stupro | CONSISTENT | TR1, KS3, V4 | solo dove l'atto ritira un sostegno; non il feticidio (ME1 di A0001, con la premessa clinica che il feticidio assicura la morte) |
| A0014 (era C9) | Autonomia corporea, rapporto consensuale con contraccezione | CONDITIONAL: "le precauzioni eliminano la responsabilità" è INCONSISTENT con "un rischio residuo accettato mantiene la responsabilità" (CR5) e con la responsabilità di un guidatore prudente (CL1) | CR5, CL1 | non viene fornito alcun modello congiunto; la posizione deve respingere entrambe quelle premesse |
| A0015 (era C10) | Un diritto "per qualunque ragione" più un divieto dell'aborto selettivo per sesso | INCONSISTENT | SS1 | |
| A0016 (era C11) | Sbagliato, ma non dovrebbe essere reato (riduzione del danno) | CONSISTENT | DR3, B5, A10 | un'affermazione empirica sugli effetti dei divieti |
| A0017 (era C12) | "Legale, quindi morale"; "succede comunque, quindi morale" | inferenza INVALID | B6, B7, Q5, DR4 | |
| A0018 (era C13) | Relativismo: giusto e sbagliato = ciò che dice la legge locale | CONSISTENT | Q8 | la schiavitù non era sbagliata dove era legale (Q9) |
| A0019 (era L6) | Argomento della menomazione (Hendricks 2019): concede che il feto non sia una persona | VALID | IA1 | premessa contestata: uccidere "menoma" |
| A0020 (era L7) | Doppio effetto (la morte mai voluta come mezzo) | CONDITIONAL: non viene fornito alcun modello del doppio effetto; DE1 mostra solo che esso contraddice il permesso aggiunto di salvare una vita (necessario per salvare una vita => lecito) sul caso della craniotomia | DE1 | il conflitto viene da quel permesso aggiunto, che A0001 adotta, non dal solo DR8, che vieta soltanto un'uccisione non necessaria; più severa di A0001 |
| A0021 (era L8) | "Mai uccidere un essere umano" (etica coerente della vita) più la pena di morte | INCONSISTENT | CL2 | con "mai uccidere un INNOCENTE": nessuna contraddizione (CL1) |
| A0022 (era L9) | "È una mia scelta" come argomento; "il feto come paziente" | critica VALID | CQ1, WP1 | CQ1 è un controesempio a "scelto implica lecito": l'inferenza non è valida; non mostra che qualcuno abbia ragionato in circolo; WP1 è la forma CS1 |
| A0023 (era C14) | Principio del futuro effettivo (Harman 1999) | VALID | AF1 | status fissato dall'atto che si giudica |
| A0024 (era C15) | Contrattualismo (diritti solo per le parti dell'accordo) | INCONSISTENT con la protezione dei neonati | CT1 | |
| A0025 (era C16) | Uguaglianza tra i sessi (i divieti gravano solo sulle donne) | VALID con una premessa sufficiente: un onere su un solo sesso non fondato sulla biologia è discriminazione (SE1); INVALID dalla sola incidenza (SE2) | SE1, SE2 | premessa contestata; non è dimostrata alcuna affermazione di necessità |
| A0026 (era C17) | "Decide la coscienza" come principio generale | INCONSISTENT con una premessa aggiunta: qualche atto approvato da una coscienza è illecito (CN1) | CN1 | il principio da solo è soddisfacibile; la contraddizione richiede quel caso aggiunto |
| A0027 (era C18) | Ritiro del sostegno dopo uno stupro (Thomson, TR1) e legittima difesa contro una minaccia innocente (McDonough, DR7); il dovere legato al ruolo di Little (1999) non è formalizzato | VALID per il ritiro del sostegno dopo uno stupro, dati il principio di Thomson, la premessa che senza consenso all'atto non vi è responsabilità per la dipendenza, l'assenza di consenso all'atto e il fatto che l'aborto ritira il sostegno (TR1); INCONSISTENT con un divieto assoluto quando la legittima difesa è una giustificazione e l'aborto salvavita conta come legittima difesa (DR7) | TR1, DR7 | la tesi di Little compare nel titolo solo come tesi non verificata: nessuna dichiarazione enuncia un dovere legato al ruolo, quindi nessun verdetto la copre; TR1 è la forma di A0013, DR7 la forma di A0002 |

Premesse empiriche usate nel dibattito pubblico (non logica: la loro verità è contestata nella
letteratura, vedere le fonti): dolore fetale prima delle 24 settimane circa (Lozier Institute contro
Lee et al. JAMA 2005, RCOG 2010); danni alla salute mentale dopo l'aborto (Coleman 2011 contro APA
2008); esiti per le donne a cui l'aborto è stato negato (Turnaway Study contro i suoi critici); effetto
dei divieti sui tassi di aborto e sulla mortalità materna (OMS 2022, Guttmacher, NASEM 2018).

Le righe A0001-A0005 e A0019-A0022 (era L1-L9) argomentano contro l'aborto, le altre (era C1-C18) a favore della sua liceità. La tabella degli ordinamenti giuridici è abortion/LAWS.md e resta separata: una legge cambia a un confine, i verdetti
qui sopra no.
