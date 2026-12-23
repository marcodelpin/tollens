[English](0001-verifier-contract.md) | **Italiano**

# ADR 0001 - Il contratto del verificatore: che cosa garantisce `ALL VERIFIED`

- Stato: accettata
- Data: 2026-12-09
- Ambito: `verify.sh`, `tools/claims.py`, `tools/controls.tsv`, `tools/depth.py` e il testo delle
  pagine che li descrivono

## Contesto

`verify.sh` stampa `ALL VERIFIED` quando ogni argomentazione di `ids.tsv` ha uno snippet che
compila, un controllo negativo respinto per il motivo previsto e una riga di tabella pubblicata
che corrisponde allo snippet. Due round di revisione esterna del materiale prima della
pubblicazione hanno trovato che la garanzia era più debole di quanto dicessero le pagine, in tre
punti.

1. **Le righe erano legate agli snippet in modo lasco.** Il controllo delle righe saltava ciò che
   non riconosceva. Una riga di verdetto con la cella dell'id vuota non era una riga di
   argomentazione, quindi nulla la controllava. Un nome di teorema scritto male nella colonna
   Teoremi non era una dichiarazione né dello snippet né della libreria, quindi veniva ignorato.
   Un codice tra parentesi seguito da altro testo, `(ME1, con la premessa clinica che ...)`, non
   corrispondeva allo schema di un codice citato, quindi il codice non veniva mai cercato; una riga
   pubblicata citava un teorema che il suo snippet non contiene. Una riga vuota dentro una tabella
   staccava dall'intestazione tutte le righe successive, così Markdown le stampava come testo
   semplice, e il controllo, che guardava solo la riga, non se ne accorgeva.
2. **Un controllo respinto veniva letto come più di quanto mostra.** Un controllo toglie una
   premessa e deve fallire la compilazione per un motivo di dimostrazione. Questo mostra che la
   dimostrazione pubblicata usa la premessa. Non mostra che la premessa sia necessaria: un'altra
   dimostrazione, o una premessa più debole, potrebbe dare comunque il verdetto. Alcuni controlli
   falliscono qualunque premessa si tolga (applicano il teorema originale e lasciano aperto il suo
   argomento), e in un caso il "gemello" che deve compilare dimostra una proprietà diversa da quella
   che il controllo toglie.
3. **I livelli di profondità potevano essere raggiunti senza evidenza.** Un livello della scala di
   profondità (una premessa con fonte, un'obiezione formalizzata, una calibrazione su un risultato
   pubblicato) poteva essere accreditato da un tag o da una nota in testo libero, mentre la pagina
   definiva informale lo stesso confronto; un valore di revisione inserito a mano sopravviveva alla
   rigenerazione senza una riga di evidenza.

## Decisione

L'uscita `ALL VERIFIED` significa esattamente ciò che le regole seguenti controllano; una pagina
non può affermare di più.

1. **Una riga è legata al suo snippet da un controllo stretto** (`tools/claims.py rows`).
   - In ogni tabella di argomentazioni (una tabella la cui intestazione comincia con `#` o `id`)
     ogni riga ha un id di argomentazione valido; una riga con la cella dell'id vuota o malformata
     è un errore, non una riga saltata.
   - Una riga di argomentazione deve far parte di una tabella (un'intestazione e una riga di
     separazione sopra di essa); una riga che Markdown stamperebbe come testo è un errore.
   - Ogni nome che la riga cita in una posizione di citazione di dimostrazione esiste nello snippet
     a cui la riga rimanda, come dichiarazione o come binder di una premessa, oppure nello snippet di
     un'altra riga che essa nomina per id. Le posizioni di citazione di dimostrazione sono: ogni
     elemento della colonna Teoremi; ogni codice che apre un gruppo tra parentesi, con o senza
     testo dopo (`(ME1)`, `(ME1, con ...)`, `(M5 e EQ4 sono ...)`); ogni nome tra apici inversi
     dentro parentesi nella colonna del verdetto Lean. Un nome citato dichiarato nella libreria ma
     non nello snippet è un errore; un nome citato non dichiarato da nessuna parte (un refuso) è un
     errore. I nomi di altre formalizzazioni e di Lean stesso sono elencati uno per uno nel
     controllo, mai riconosciuti per schema.
   - L'intestazione dello snippet concorda con la sua riga. La sua riga `Check:` nomina il percorso
     dello snippet stesso. Ogni cella del verdetto, in entrambe le lingue, contiene una parola
     chiave di verdetto (VALID, INVALID, INCONSISTENT, CONSISTENT, CONDITIONAL; le pagine italiane
     possono stampare VALIDO, INVALIDO, INCONSISTENTE, CONSISTENTE, CONDIZIONALE), e la cella
     italiana nomina le stesse parole chiave di quella inglese. Dove la colonna del verdetto
     contiene solo il verdetto (le posizioni sull'aborto, i cui teoremi hanno una colonna propria)
     il `Verdict:` dell'intestazione è uguale alla cella, qualificazioni comprese; dove la cella
     contiene anche i nomi dei teoremi e la spiegazione (le altre tabelle) l'intestazione è un
     riassunto e nomina le stesse parole chiave di verdetto della cella.
   - Qualsiasi errore rende impossibile `ALL VERIFIED`.
   - Accanto ai controlli, `tools/claims.py coverage` riporta, per tema, le ipotesi dei
     teoremi citati i cui nomi le pagine inglesi non menzionano mai. Il conteggio è una guida per
     la revisione, non un controllo: una pagina può descrivere una premessa con altre parole.
2. **Un controllo negativo afferma solo che la dimostrazione pubblicata usa la premessa.** Le
   pagine dicono "la dimostrazione usa questa premessa", non "la premessa è necessaria". La
   necessità di una premessa si afferma solo dove per essa è nominato un teorema di contromodello:
   una dichiarazione che costruisce un modello in cui le altre premesse valgono e la conclusione
   fallisce. Il manifesto dei controlli registra, per ogni blocco di controllo, la dichiarazione
   del contromodello (`model:<dichiarazione>`) oppure che il blocco mostra solo l'uso nella
   dimostrazione; un blocco che nomina un modello che lo snippet o il controllo non dichiara
   fallisce, e un gemello deve enunciare la stessa proprietà del blocco che accompagna.
3. **I criteri di profondità richiedono un'evidenza esplicita.** Un livello è accreditato solo
   quando i file nominano l'evidenza: una fonte sulla riga stessa della premessa, un'obiezione o una
   replica che è un teorema o una riga, una calibrazione che nomina il risultato formale pubblicato
   e dichiara l'accordo. Una pagina che definisce informale un confronto non lo conta come
   calibrazione formale. Un valore di revisione diverso da machine-checked richiede una riga di
   evidenza della revisione; senza di essa il valore derivato è machine-checked.

## Conseguenze

- La regola 1 è applicata da `tools/claims.py rows` a partire da questa modifica, con test
  unitari in `tools/test_claims.py` per la cella dell'id vuota, il nome sconosciuto e il codice tra
  parentesi seguito da testo. Le righe che il controllo stretto respinge restano respinte finché la
  riga o lo snippet non vengono corretti; non sono esentate.
- Le regole 2 e 3 cambiano il testo del README principale e delle pagine dei temi, le colonne di
  `tools/controls.tsv` e la derivazione in `tools/depth.py`. Sono vincolanti dalla data di questo
  documento; ogni controllo viene aggiunto con un test che fallisce sul materiale precedente alla
  modifica.
- Il costo è che il controllo respinge alcune righe che un lettore capirebbe, per esempio un
  confronto strutturale scritto come codice tra parentesi. Il rimedio è aggiungere allo snippet la
  dichiarazione citata oppure, dove il riferimento è un confronto e non una dimostrazione,
  riformulare la riga in modo che lo dica esplicitamente; mai allentare il controllo.

## Aggiornamento 2026-12-22: verifica degli assiomi su tutta la libreria

`verify.sh` legge i resoconti degli assiomi solo per le dichiarazioni nominate dagli snippet, quindi un
teorema della libreria che nessuno snippet nomina poteva poggiare su `native_decide` senza alcun
errore. `tools/AxiomAudit.lean`, un passo separato della CI (`lake env lean tools/AxiomAudit.lean`,
dopo `lake build`), raccoglie ora gli assiomi di ogni dichiarazione di ogni modulo della libreria,
comprese quelle private, e fallisce se uno di essi non è `propext`, `Classical.choice` o
`Quot.sound`, oppure se un file sotto `Proofs/` non è raggiunto da `Proofs.lean`. Che cosa non si
aggiunge: la verifica dice che nessuna dimostrazione usa altri assiomi, non che un teorema enunci ciò che
dice la sua riga o la sua fonte, e non è un secondo controllo delle dimostrazioni. `ALL VERIFIED`
viene da `verify.sh`, che non esegue questa verifica: sono due risultati separati, e la CI li
richiede entrambi.

## Aggiornamento 2026-12-22: la libreria accettata da verificatori esterni

Lean 4.37 può esportare un progetto e far ripercorrere l'esportazione a verificatori diversi dal proprio
kernel (`lake check --paranoid`). Il 22 dicembre 2026, con Lean 4.37.1, l'intera libreria è stata accettata
dal kernel di Lean, dalla sua variante `paranoid` e da quattro verificatori esterni: `lean4lean`, `nanoda`,
`con-leche` e `con-ron`, senza assiomi oltre a `propext`, `Classical.choice` e `Quot.sound`. L'esecuzione
copre circa 63.800 dichiarazioni, per la maggior parte del nucleo di Lean che la libreria importa.

Comando, dalla radice del repository dopo `lake build`, su una macchina senza `bubblewrap`:
`lake check --paranoid --inadvisably-no-sandbox`. Richiede circa 12 minuti e 1,6 GB di memoria; con
`bubblewrap` installato si omette l'ultima opzione.

Che cosa aggiunge: una dimostrazione accettata per un difetto di un verificatore dovrebbe superare anche
gli altri. Che cosa non aggiunge: non dice nulla sulla fedeltà di un enunciato alla sua fonte, e gli
snippet sono coperti attraverso le dichiarazioni della libreria che copiano, non da soli.

## Aggiornamento 2026-12-23: i verificatori esterni girano nella CI

Fino a questa data il controllo si eseguiva a mano, e questa pagina diceva che si eseguiva prima di una
pubblicazione. Per alcune pubblicazioni del 22 e del 23 dicembre 2026 non è stato fatto. È stato rifatto il 23 dicembre,
ed entrambi i repository sono stati accettati.

Ora un lavoro della CI, `checkers`, esegue `lake check --paranoid` a ogni push, qui e in tollens-debates,
dentro l'ambiente isolato. `tools/kernels.py` legge il rapporto e dà esito positivo solo se ciascuna delle sei
verifiche vi compare con successo. Conta quando si aggiorna Lean: Lean 4.38 per il momento non include
`lean4lean` e `nanoda`, e senza quell'elenco il lavoro continuerebbe a passare con due verificatori in meno di quelli che questa
pagina nomina.

Il lavoro parte dopo un push: per circa un quarto d'ora una versione è pubblica prima che se ne conosca
l'esito.
