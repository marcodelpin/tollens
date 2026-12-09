[English](README.md) | **Italiano**

# Fine vita - le premesse del dominio dell'aborto, riusate

Stato dell'analisi: profondità 2: 5 righe (criteri soddisfatti singolarmente, su 5 righe: fonte per ogni premessa 5, obiezioni e repliche 0, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/EndOfLife/EndOfLife.lean`, un blocco
per riga (A0119-A0123); ogni riga ha uno snippet autonomo `end-of-life/snippets/<id>.lean` e un
controllo negativo `end-of-life/controls/<id>_control.lean`.

Questo dominio mette alla prova il RIUSO. Le premesse morali già formalizzate nel dominio
dell'aborto (il divieto di uccidere una persona innocente, il valore di un futuro, il permesso di
Thomson di ritirare il sostegno con consenso, il doppio effetto, il divieto categorico di IVF1,
l'argomento "morirà comunque") sono applicate, invariate, a quattro questioni di fine vita:
l'eutanasia attiva volontaria, la sospensione di trattamenti di sostegno vitale su richiesta del
paziente, la sedazione palliativa con un'anticipazione prevista della morte, il suicidio
assistito. La domanda è se le stesse premesse diano verdetti coerenti nei due domini e, dove non
lo fanno, quali premesse sono in conflitto.

Come si riusa una premessa. I teoremi sull'aborto sono enunciati per qualsiasi tipo di atti e di
esseri; l'atto di cui parlano è una variabile vincolata (lì si chiama `abortion` o `rapeCase`). I
teoremi sul fine vita sono dimostrati APPLICANDO il teorema sull'aborto all'atto di fine vita:
Lean controlla così che la premessa, parola per parola la stessa formula, dia il verdetto
indicato sul nuovo atto. Dove nessuna premessa del dominio dell'aborto si adatta, la premessa è
riscritta, e la riga e il commento di documentazione in Lean dicono perché. Un verdetto dice che
cosa segue da quali premesse; non dice mai quale premessa è vera.

## Gli insiemi di premesse

| id | insieme di premesse | verdetti | premessa che decide |
|----|---------------------|----------|---------------------|
| A0119 | Eutanasia attiva volontaria: il divieto di uccidere una persona innocente (P5 dell'argomento A1 sull'aborto), il valore di un futuro (M1, Marquis), e la premessa della richiesta dell'altra parte | VALID: P5 la vieta, con P1 (ogni organismo umano è una persona) e le premesse sul caso che il paziente è un organismo umano, è innocente e viene ucciso, con il teorema A1 sull'aborto (`EL1_vae_ban_from_substance`); VALID: M1 la vieta quando il futuro del paziente ha valore, con A2 (`EL1_vae_ban_from_future`); VALID: la premessa della richiesta permette un'uccisione richiesta di un paziente il cui futuro non è un bene per lui (`noGoodFuture`, un'ipotesi di questa prova) (`EL1_vae_permitted_by_request`); INCONSISTENT: P5 con il permesso, dato che il paziente è una persona, innocente e ucciso, con il teorema C1 sull'aborto (`EL1_ban_vs_permission_inconsistent`); CONSISTENT: M1 con la premessa della richiesta e un'eutanasia permessa (`EL1_future_account_model`) | per P5: la premessa universale P1, che l'accordo sul fatto che questo paziente è una persona non stabilisce, e se il paziente conta come innocente e l'atto come uccisione; per M1: M2, se il futuro del paziente ha valore, che la prova del permesso nega per questo paziente |
| A0120 | Sospensione di trattamenti di sostegno vitale su richiesta del paziente: la T2 di Thomson letta per il trattamento, il divieto categorico di IVF1, e la classificazione della sospensione | VALID: il permesso di rifiuto la permette, con il teorema B2 sull'aborto (`EL2_withdrawal_permitted`); INCONSISTENT: il divieto categorico + il permesso di rifiuto + "la sospensione su richiesta uccide un innocente", con le premesse sul caso che l'atto sospende il trattamento ed è richiesto, con IVF1 (`EL2_ban_refusal_killing_inconsistent`); CONSISTENT: il divieto e il permesso di rifiuto insieme quando la sospensione è un lasciar morire e l'eutanasia è un'uccisione (`EL2_letting_die_model`) | `withdrawalKills`: se sospendere il trattamento è uccidere o lasciar morire (la distinzione tra fare e permettere) |
| A0121 | Sedazione palliativa con un'anticipazione prevista della morte: le due clausole del doppio effetto (DE1 del dominio dell'aborto, la clausola del mezzo; la clausola dell'effetto collaterale riscritta con quattro condizioni modellate sulla formulazione di Mangan come la riporta la voce della SEP; a differenza della sua, non richiedono che l'effetto buono sia voluto, e la terza dice che l'effetto cattivo non è voluto come mezzo, `IntendedAsMeans`) | VALID: la clausola dell'effetto collaterale permette la sedazione, dato che la sedazione è un atto buono o indifferente, che l'anticipazione della morte non è né voluta né voluta come mezzo del sollievo, e che il sollievo la supera (`EL3_sedation_permitted`); VALID: la clausola del mezzo vieta l'eutanasia, data `deathIsMeans` (la morte è voluta come mezzo del sollievo) (`EL3_vae_forbidden_as_means`); INCONSISTENT: la clausola dell'effetto collaterale con un divieto di ogni atto che anticipa la morte di un innocente, date le stesse quattro condizioni per la sedazione e che essa anticipa la morte di un innocente, con IVF1 (`EL3_side_effect_vs_hastening_ban_inconsistent`); CONSISTENT: le due clausole, sedazione permessa ed eutanasia vietata (`EL3_double_effect_model`) | `notMeans` e `notIntended`: se la morte è un effetto collaterale, o voluta, o il mezzo del sollievo; le altre due condizioni, `goodAct` e `proportionate`, sono giudizi morali di cui il permesso ha bisogno anch'esso |
| A0122 | Suicidio assistito: P5 applicata al suicidio come uccisione (che la vittima sia l'agente è la lettura della pagina, non fa parte dell'enunciato in Lean), con la complicità; contro, l'autonomia sulle scelte che riguardano sé stessi, con un permesso di assistere | VALID: P5 applicata al suicidio e la complicità vietano l'assistenza, con le premesse sul caso che il suicidio è un'uccisione la cui vittima è una persona ed è innocente e che l'atto lo assiste (`selfKilling`, `hP`, `hI`, `assists`) (`EL4_assistance_forbidden`); VALID: l'autonomia e il permesso di assistere la permettono, con le premesse sul caso che il suicidio è una scelta che riguarda sé, che l'atto lo assiste e che l'assistenza è richiesta (`choice`, `assists`, `requested`) (`EL4_assistance_permitted`); INCONSISTENT: P5 applicata al suicidio con l'autonomia, con il teorema C1 sull'aborto (`EL4_self_killing_ban_vs_autonomy_inconsistent`) | `selfKilling`: se il suicidio è un'uccisione coperta da P5; in Lean dice solo `Kills suicide`, senza una funzione agente, quindi leggere la vittima come l'agente è l'interpretazione della pagina |
| A0123 | Un solo insieme di premesse nei due domini: la T2 di Thomson nella forma di B2 (il ritiro del sostegno con consenso; A0013, la posizione sul caso di stupro, poggia sulle sue premesse TR1, KS3 e V4, che non sono nel modello), ME1 (assicurare la morte è uccidere), DR8 (la norma qualificata di A0001), il permesso di rifiuto (A0120) e il doppio effetto (A0121); contro, l'equivalenza tra uccidere e lasciar morire (Rachels) | INCONSISTENT: l'equivalenza + il permesso di rifiuto + il divieto categorico + "l'eutanasia uccide un innocente" + la premessa che questa eutanasia è la controparte di questa sospensione (lo stesso paziente, le circostanze per il resto uguali), con le premesse sul caso che l'atto sospende il trattamento ed è richiesto, con IVF1 (`EL5_equivalence_inconsistent`); INCONSISTENT: "morirà comunque, quindi lo si può uccidere" (l'argomento dell'anomalia letale del dominio dell'aborto) con un divieto di uccidere un paziente terminale, con LA1 (`EL5_will_die_anyway_link`); CONSISTENT: T2, ME1, DR8, A0120 e A0121 in un unico modello dei due domini, con sospensione del sostegno, sospensione del trattamento e sedazione permesse, feticidio, eutanasia e suicidio assistito no, e la sospensione del trattamento e l'eutanasia come controparti (`EL5_two_domain_model`) | `equivalence`: nel modello è falsa per quella coppia di controparti; chi tiene le premesse nominate sopra ottiene verdetti coerenti nei due domini rifiutandola, e chi tiene l'equivalenza e le premesse sul caso (`withdraws`, `requested`) deve abbandonare il divieto, il permesso di rifiuto, "l'eutanasia uccide un innocente" o la premessa che i due atti sono controparti |

### Che cosa le righe mostrano, e che cosa no

- **Le stesse premesse danno verdetti coerenti** quando sono la T2 (nella forma di B2), ME1 e DR8
  insieme al permesso di rifiuto e al doppio effetto: A0123 dà un unico modello di tutte nei due
  domini. In quel modello la linea passa tra il ritirare (il sostegno o il trattamento) e
  l'assicurare la morte (feticidio, eutanasia, suicidio assistito). Le premesse che la riga A0013
  cita (TR1, KS3, V4) non sono in quel modello.
- **Insiemi in conflitto.** Un divieto categorico di uccidere innocenti è in conflitto con un
  permesso di sospendere il trattamento su richiesta insieme alla premessa che la sospensione è
  l'uccisione di un innocente (A0120); la prova usa anche le premesse sul caso che l'atto sospende il trattamento
  ed è richiesto. Il modello di A0120 toglie solo la classificazione e mostra che il resto è
  coerente senza di essa; nessun'altra eliminazione è controllata, quindi l'insieme non è
  dichiarato minimo. L'equivalenza tra uccidere e lasciar morire, applicata a un'eutanasia che è
  la controparte di una sospensione richiesta (lo stesso paziente, le circostanze per il resto
  uguali), trasforma il permesso di rifiuto in un permesso per quell'uccisione, che il divieto
  vieta (A0123); senza una tale coppia di controparti queste premesse non sono in conflitto.
  L'argomento "morirà comunque" del dominio dell'aborto è incoerente con un divieto di uccidere un
  paziente terminale (A0123, il teorema LA1 sull'aborto applicato invariato).
- **Quale premessa abbandonare non è deciso qui.** Ogni incoerenza nomina le premesse che non
  possono valere tutte; Lean non dice quale sia falsa.
- **Non mostrato.** Un modello è dato solo dove la riga dice CONSISTENT; nessuna riga afferma che
  una premessa è necessaria per il suo verdetto, tranne dove un modello lo nomina
  (`tools/controls.tsv`, colonna `claim`).

### Le premesse in parole e le loro fonti

- **P5, il divieto di uccidere una persona innocente (A0119, A0122)**: la premessa morale
  dell'argomento A1 sull'aborto (`Proofs/Abortion/Abortion.lean`), riusata invariata. La prova di
  A0119 usa anche P1, che ogni organismo umano è una persona (una premessa universale di A1), e
  P2, che il paziente è un organismo umano; che questo paziente sia una persona è comunemente
  accettato, ma quell'accordo non stabilisce la P1 universale. In A0122 `selfKilling` dice solo
  che il suicidio è un'uccisione (`Kills suicide`): il teorema ha una funzione vittima e nessuna
  funzione agente, quindi applicare P5 a un'uccisione la cui vittima è l'agente è
  un'interpretazione di questa pagina, dichiarata come tale.
- **M1, il valore di un futuro (A0119)**: Marquis 1989 (F0154), premessa M1 di A2, riusata
  invariata; il qualificatore "prima facie" di Marquis è tolto come in A2. M2, che il futuro del
  paziente ha valore, è ciò di cui il divieto ha bisogno. La prova del permesso assume il
  contrario per questo paziente (`noGoodFuture`); è un'ipotesi di quella prova, non un impegno di
  chiunque sia favorevole ad accogliere una richiesta.
- **La premessa della richiesta (A0119), l'autonomia e il permesso di assistere (A0122)**: le
  posizioni esaminate nella voce "Voluntary Euthanasia" della Stanford Encyclopedia of Philosophy
  (F0155), riscritte perché nessuna premessa del dominio dell'aborto parla di un'uccisione chiesta
  da chi viene ucciso (Q3 di B1 richiede che chi viene ucciso non sia una persona; T2 di B2 è il
  consenso di chi ritira il sostegno).
- **Il permesso di rifiuto (A0120)**: la formula della T2 di Thomson (Thomson 1971, F0006),
  applicata attraverso il teorema B2 sull'aborto con "sospende il trattamento" al posto di
  "ritira il sostegno corporeo" e la richiesta del paziente al posto del consenso. Stessa formula,
  altra lettura: la logica non decide se chi tiene T2 tiene anche questa lettura. La
  classificazione della sospensione come uccidere o lasciar morire è la questione del fare e del
  permettere (SEP "Doing vs. Allowing Harm", F0103).
- **Il doppio effetto (A0121, A0123)**: la clausola del mezzo è `doubleEffect` di DE1 (riga A0020
  sull'aborto); la clausola dell'effetto collaterale è riscritta in forma generale (la riga A0074
  sul carrello la enuncia sui propri casi fissati), con quattro condizioni modellate sulla
  formulazione di Mangan come la riporta la voce SEP "Doctrine of Double Effect" (F0101). In quella
  formulazione l'atto è in sé buono o indifferente, è voluto l'effetto buono e non quello cattivo,
  l'effetto buono non è prodotto per mezzo di quello cattivo, e c'è una ragione proporzionata. Le
  quattro premesse in Lean (`goodAct`, `notIntended`, `notMeans`, `proportionate`) se ne
  discostano: non richiedono che l'effetto buono sia voluto, e la terza dice che l'effetto cattivo
  non è voluto come mezzo (`IntendedAsMeans`), non che non provochi quello buono. Scriverle così è
  una ricostruzione di questa pagina.
  Che la sedazione anticipi la morte è una premessa sul caso considerato, non un'affermazione
  empirica fatta qui.
- **Il divieto categorico (A0120, A0121, A0123)**: `noKillingInnocents` di IVF1 (riga A0004
  sull'aborto), riusato invariato; in A0121 lo stesso teorema è applicato con "anticipa la morte
  di un innocente" al posto di "uccide un innocente".
- **L'equivalenza tra uccidere e lasciar morire (A0123)**: Rachels 1975 (F0153), scritta come
  premessa (se lasciar morire un paziente su sua richiesta è permesso, lo è anche uccidere lo
  stesso paziente su sua richiesta nelle stesse circostanze); una parafrasi, non una citazione.
  La premessa `counterpart` dice che l'eutanasia e la sospensione sono una tale coppia (lo stesso
  paziente, le circostanze per il resto uguali, che è ciò su cui si regge il confronto di
  Rachels); il conflitto di A0123 ne ha bisogno.
- **"Morirà comunque" (A0123)**: LA1 di `Proofs/Abortion/Phase2Remaining.lean`, riusato invariato.
- **ME1, DR8 e T2 nel modello (A0123)**: la T2 nella forma di B2 (la riga A0013
  sull'aborto poggia sulle sue premesse, TR1, KS3 e V4, che non sono nel modello), e ME1 e DR8
  della riga A0001 sull'aborto, qui come clausole del modello.

Le opere nominate sopra non sono state rilette per questa pagina: le loro posizioni sono prese
come le enunciano le pagine sull'aborto e sui classici, o come le riassumono le voci SEP nominate.

## Disposizioni di legge

Nessuna riga di questa pagina poggia su una disposizione di legge. Un argomento successivo
formalizza una sentenza.

## Come verificare

```
bash verify.sh                           # tutte le tabelle, quella sul fine vita per ultima
lean end-of-life/snippets/A0123.lean        # una riga
lake build                               # tutta la libreria, Proofs/EndOfLife/EndOfLife.lean compreso
```
