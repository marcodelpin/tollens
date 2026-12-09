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
| A0119 | Eutanasia attiva volontaria: il divieto di uccidere una persona innocente (P5 dell'argomento A1 sull'aborto), il valore di un futuro (M1, Marquis), e la premessa della richiesta dell'altra parte | VALID: P5 la vieta, con il teorema A1 sull'aborto (`EL1_vae_ban_from_substance`); VALID: M1 la vieta quando il futuro del paziente ha valore, con A2 (`EL1_vae_ban_from_future`); VALID: la premessa della richiesta la permette (`EL1_vae_permitted_by_request`); INCONSISTENT: P5 con il permesso, con il teorema C1 sull'aborto (`EL1_ban_vs_permission_inconsistent`); CONSISTENT: M1 con la premessa della richiesta e un'eutanasia permessa (`EL1_future_account_model`) | per P5: se il paziente conta come innocente e l'atto come uccisione; per M1: M2, se il futuro del paziente ha valore, che è il punto in cui le due parti si separano |
| A0120 | Sospensione di trattamenti di sostegno vitale su richiesta del paziente: la T2 di Thomson letta per il trattamento, il divieto categorico di IVF1, e la classificazione della sospensione | VALID: il permesso di rifiuto la permette, con il teorema B2 sull'aborto (`EL2_withdrawal_permitted`); INCONSISTENT: il divieto categorico + il permesso di rifiuto + "la sospensione su richiesta uccide un innocente", con IVF1 (`EL2_ban_refusal_killing_inconsistent`); CONSISTENT: il divieto e il permesso di rifiuto insieme quando la sospensione è un lasciar morire e l'eutanasia è un'uccisione (`EL2_letting_die_model`) | `withdrawalKills`: se sospendere il trattamento è uccidere o lasciar morire (la distinzione tra fare e permettere) |
| A0121 | Sedazione palliativa con un'anticipazione prevista della morte: le due clausole del doppio effetto (DE1 del dominio dell'aborto, la clausola del mezzo; la clausola dell'effetto collaterale riscritta) | VALID: la clausola dell'effetto collaterale permette la sedazione (`EL3_sedation_permitted`); VALID: la clausola del mezzo vieta l'eutanasia (`EL3_vae_forbidden_as_means`); INCONSISTENT: la clausola dell'effetto collaterale con un divieto di ogni atto che anticipa la morte di un innocente, con IVF1 (`EL3_side_effect_vs_hastening_ban_inconsistent`); CONSISTENT: le due clausole, sedazione permessa ed eutanasia vietata (`EL3_double_effect_model`) | `notMeans`: se la morte è un effetto collaterale o il mezzo del sollievo |
| A0122 | Suicidio assistito: P5 letta come estesa all'uccisione di sé, con la complicità; contro, l'autonomia sulle scelte che riguardano sé stessi, con un permesso di assistere | VALID: P5 estesa all'uccisione di sé e la complicità vietano l'assistenza (`EL4_assistance_forbidden`); VALID: l'autonomia e il permesso di assistere la permettono (`EL4_assistance_permitted`); INCONSISTENT: P5 estesa all'uccisione di sé con l'autonomia, con il teorema C1 sull'aborto (`EL4_self_killing_ban_vs_autonomy_inconsistent`) | `selfKilling`: se P5 copre un'uccisione la cui vittima è l'agente |
| A0123 | Un solo insieme di premesse nei due domini: le premesse di A0013 (la T2 di Thomson), ME1 (assicurare la morte è uccidere), DR8 (la norma qualificata di A0001), il permesso di rifiuto (A0120) e il doppio effetto (A0121); contro, l'equivalenza tra uccidere e lasciar morire (Rachels) | INCONSISTENT: l'equivalenza + il permesso di rifiuto + il divieto categorico + "l'eutanasia uccide un innocente", con IVF1 (`EL5_equivalence_inconsistent`); INCONSISTENT: "morirà comunque, quindi lo si può uccidere" (l'argomento dell'anomalia letale del dominio dell'aborto) con un divieto di uccidere un paziente terminale, con LA1 (`EL5_will_die_anyway_link`); CONSISTENT: le premesse di A0013, ME1, DR8, A0120 e A0121 in un unico modello dei due domini, con sospensione del sostegno, sospensione del trattamento e sedazione permesse, feticidio, eutanasia e suicidio assistito no (`EL5_two_domain_model`) | `equivalence`: nel modello è falsa; chi tiene le premesse sull'aborto nominate sopra ottiene verdetti coerenti nei due domini rifiutandola, e chi tiene l'equivalenza deve abbandonare il divieto, il permesso di rifiuto o "l'eutanasia uccide un innocente" |

### Che cosa le righe mostrano, e che cosa no

- **Le stesse premesse danno verdetti coerenti** quando sono le premesse di A0013, ME1 e DR8
  insieme al permesso di rifiuto e al doppio effetto: A0123 dà un unico modello di tutte nei due
  domini. In quel modello la linea passa tra il ritirare (il sostegno o il trattamento) e
  l'assicurare la morte (feticidio, eutanasia, suicidio assistito).
- **Insiemi minimi in conflitto.** Un divieto categorico di uccidere innocenti è incoerente con un
  permesso di sospendere il trattamento su richiesta solo insieme alla premessa che la sospensione
  è un'uccisione (A0120): le tre affermazioni sono l'insieme in conflitto, e il modello di A0120
  mostra che il divieto e il permesso da soli sono coerenti. L'equivalenza tra uccidere e lasciar
  morire trasforma il permesso di rifiuto in un permesso di uccidere su richiesta, che il divieto
  vieta (A0123). L'argomento "morirà comunque" del dominio dell'aborto è incoerente con un divieto
  di uccidere un paziente terminale (A0123, il teorema LA1 sull'aborto applicato invariato).
- **Quale premessa abbandonare non è deciso qui.** Ogni incoerenza nomina le premesse che non
  possono valere tutte; Lean non dice quale sia falsa.
- **Non mostrato.** Un modello è dato solo dove la riga dice CONSISTENT; nessuna riga afferma che
  una premessa è necessaria per il suo verdetto, tranne dove un modello lo nomina
  (`tools/controls.tsv`, colonna `claim`).

### Le premesse in parole e le loro fonti

- **P5, il divieto di uccidere una persona innocente (A0119, A0122)**: la premessa morale
  dell'argomento A1 sull'aborto (`Proofs/Abortion/Abortion.lean`), riusata invariata; per un
  paziente le premesse che un organismo umano è una persona (P1, P2) non sono in discussione.
  Leggere P5 come estesa a un'uccisione la cui vittima è l'agente (A0122, `selfKilling`) è una
  premessa interpretativa, dichiarata come tale.
- **M1, il valore di un futuro (A0119)**: Marquis 1989 (F0154), premessa M1 di A2, riusata
  invariata; il qualificatore "prima facie" di Marquis è tolto come in A2. M2, che il futuro del
  paziente ha valore, è la premessa che la parte della richiesta nega.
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
  sul carrello la enuncia sui propri casi fissati); entrambe come nella voce SEP "Doctrine of
  Double Effect" (F0101). Che la sedazione anticipi la morte è una premessa sul caso considerato,
  non un'affermazione empirica fatta qui.
- **Il divieto categorico (A0120, A0121, A0123)**: `noKillingInnocents` di IVF1 (riga A0004
  sull'aborto), riusato invariato; in A0121 lo stesso teorema è applicato con "anticipa la morte
  di un innocente" al posto di "uccide un innocente".
- **L'equivalenza tra uccidere e lasciar morire (A0123)**: Rachels 1975 (F0153), scritta come
  premessa (se lasciar morire un paziente su sua richiesta è permesso, lo è anche uccidere lo
  stesso paziente su sua richiesta nelle stesse circostanze); una parafrasi, non una citazione.
- **"Morirà comunque" (A0123)**: LA1 di `Proofs/Abortion/Phase2Remaining.lean`, riusato invariato.
- **ME1, DR8 e T2 nel modello (A0123)**: le premesse delle righe A0001 e A0013 sull'aborto, qui
  come clausole del modello.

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
