[English](README.md) | **Italiano**

# Fondamenti comuni - Proofs/Core/

I concetti che più argomentazioni usano sono definiti UNA SOLA VOLTA, in `Proofs/Core/`, con i loro
lemmi di base; i file delle argomentazioni li importano invece di ridefinirli (`Proofs/Core.lean` li
importa tutti).
I file su aborto ed economia nominati sotto (`Debates/...`) sono nel repository [tollens-debates](https://github.com/marcodelpin/tollens-debates),
che importa lo stesso Core.

- `Proofs/Core/Verdicts.lean` - il vocabolario dei verdetti come forme di enunciato: `Entails` (VALID),
  `Countermodel` (INVALID), `Inconsistent`, `Model` (CONSISTENT); un solo controesempio confuta la
  forma, un insieme incoerente implica qualunque cosa (usato da A0058 per l'esplosione classica), un
  modello confuta l'incoerenza.
- `Proofs/Core/Modal.lean` - mondi possibili: `MProp`, `Property`, `Box`, `Dia`, `Valid`, le
  condizioni sui frame (riflessivo, simmetrico, transitivo, seriale, universale) e gli assiomi che
  esse rendono validi (K, T, B, 4, D; con il frame universale, necessario = vero in ogni mondo). Usato
  da Gödel (A0028, A0029), Cartesio (A0039, A0040), Spinoza (A0041) e Tommaso d'Aquino (A0034, A0035). Inoltre la
  distinzione di portata (la necessità della conseguenza non è la necessità del conseguente,
  `consequence_not_consequent`), usata da A0066-A0067.
- `Proofs/Core/Regress.lean` - buona fondatezza ("nessun regresso all'infinito"): elementi minimali,
  irriflessività, nessuna catena discendente infinita. Usato da Tommaso d'Aquino (A0033-A0035), da Hume
  contro Paley (A0049) e dalla lettura a catena di Copleston (A0070).
- `Proofs/Core/Descriptions.lean` - descrizioni definite in una logica libera negativa (`Is`, `FEx`,
  `FreeDescLogic`, Teoremi sulle descrizioni 1-3). Usato da Anselmo e Gaunilone (A0031, A0032) e dal cogito
  (A0053).
- `Proofs/Core/Greater.lean` - "maggiore di": `NoneGreater`, `Connected`, `NoMaximum`, unicità della
  cosa massimale. Usato da A0031, A0032. Inoltre la forma classica, con ogni membro del tipo contato:
  `Maximal`, `Unbounded`, e senza un massimo nulla è massimale. Usato dal migliore dei mondi possibili
  di Leibniz (A0043) e da Leibniz contro Voltaire (A0046).
- `Proofs/Core/Deontic.lean` - obbligo e permesso: la lettura sugli atti (un "lecito"/"vietato"
  primitivo, come nei file sull'aborto e in Kant) e la logica deontica standard sui mondi, dove un
  conflitto di obblighi è incoerente solo sotto la condizione sui frame D.
- `Proofs/Core/Sufficiency.lean` - condizioni sufficienti (`Sufficient P Q`: ogni P è Q):
  transitività, un solo caso confuta un'affermazione di sufficienza, rafforzare la condizione la
  conserva, se "P e R" è insufficiente, lo è anche P da solo. Usato dalla stanza cinese (A0076-A0077), da
  Turing (A0078) e dall'argomento del linguaggio privato (A0085-A0086).
- `Proofs/Core/SelfApplication.lean` - una tesi che nega uno status a ogni membro di una classe,
  essendo essa stessa un membro e rivendicando quello status, confuta sé stessa (`self_application`);
  le due vie d'uscita (non rientrare nel proprio ambito, o non rivendicare lo status) hanno ciascuna un
  modello. Usato dal prospettivismo di Nietzsche (A0061) e dal Tractatus (A0079).
- `Proofs/Core/Paraconsistent.lean` - la LP di Priest: tre valori, t e b designati; l'esplosione
  fallisce (p := b, q := f), l'introduzione della disgiunzione vale e il sillogismo disgiuntivo
  fallisce, senza il valore b nessuna contraddizione è designata. Spostato dal file di Hegel; usato da
  Hegel (A0058) e dalle lezioni del 1939 (A0081-A0082).
- `Proofs/Core/QuantifierShift.lean` - "ogni x ha qualche y" non dà "qualche y per ogni x". Il passo
  della Tertia via (A0034); un solo pensatore per tutti i pensieri nell'obiezione di Lichtenberg (A0054);
  una sola madre di tutti gli uomini nella replica di Russell a Copleston (A0071).
- `Proofs/Core/Equivocation.lean` - una parola, due predicati: non valido senza una premessa ponte,
  valido con essa. Usato da `Debates/Abortion/Abortion.lean` (A6), `Debates/Abortion/NotYetHuman.lean` (N5), dal primo paralogismo di Kant (A0055),
  `Debates/Abortion/Phase2UniversalRights.lean` (U1) e `Debates/Abortion/Phase2Equality.lean` (EQ3).
- `Proofs/Core/Diagonal.lean` - l'argomento diagonale: nessuna funzione dai concetti su un tipo al
  tipo stesso tiene distinti concetti diversi, e nessuna famiglia indicizzata da un tipo contiene tutti
  i suoi concetti. Usato dalla Legge fondamentale V di Frege e dal paradosso di Russell (A0062) e dalla
  lettura tipata (A0063).
- `Proofs/Core/Indiscernibles.lean` - indiscernibilità relativa a una famiglia di qualità e identità
  degli indiscernibili (`Indiscernible`, `PII`): gli identici sono indiscernibili; con "essere identico
  a x" tra le qualità il principio è banale; due indiscernibili distinti lo confutano; con esso una
  funzione che conserva le qualità non sposta nulla. Usato da Leibniz e Clarke (A0072), dalle due sfere
  di Black (A0073) e dall'argomento di Socrate nell'Eutifrone (A0068: gli identici sono indiscernibili).

I nomi e gli enunciati dei teoremi non sono cambiati: dove un lemma è stato spostato in Core (per
esempio `wf_min`, `desc_thm1`), il file dell'argomentazione mantiene un teorema con lo stesso nome e lo
stesso enunciato la cui dimostrazione è il lemma di Core. Gli snippet restano autonomi: incorporano le
definizioni di Core che usano.

I file che non importano Core non definiscono nessuno di questi concetti: i file sull'aborto
enunciano le loro premesse morali con un `Permissible` primitivo (la lettura sugli atti di
`Deontic.lean`, scritta in linea) e definiscono `Homicide` una sola volta, in
`Debates/Abortion/Definitions.lean` (`Debates/Abortion/NotYetHuman.lean` usa quella definizione); Condorcet (A0030) è un
calcolo; Pascal (A0050-A0052) confronta valori attesi con un massimo infinito, un atto strettamente
maggiore di tutti piuttosto che uno massimale; la logica intuizionista di A0064-A0065 è un calcolo a sé;
il file di economia lavora sugli interi. Il file di Kant (A0036-A0038) mantiene il proprio vocabolario
deontico: `prohibited` è un primitivo delle MASSIME, con la Formula della legge universale come
premessa su di esso, e i doveri di A0037 sono condizioni sulla risposta scelta, non obblighi su mondi
ideali; sostituirli con `Forbidden` (definito a partire da un `Permissible` primitivo degli atti) o con
`Ob`/`Pm` cambierebbe gli enunciati. `Core/Examples.lean` (un'appendice di primi esperimenti) usa
`Core.Modal.Box` per la conoscenza e il profilo di `Classics/Condorcet.lean`.
