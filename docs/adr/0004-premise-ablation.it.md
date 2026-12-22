[English](0004-premise-ablation.md) | **Italiano**

# ADR 0004 - Premesse necessarie, superflue, insieme: che cosa può dire lo strumento

- Stato: accettata
- Data: 2026-12-22
- Ambito: `tools/Ablation.lean`, `tools/ablation.tsv`, `tools/ablation-report.tsv`, `docs/PREMISES.it.md`
- Precisa: [ADR 0001](0001-verifier-contract.it.md)

## Contesto

Un verdetto VALIDO dice che la conclusione segue. Non dice che le premesse possono valere insieme: da
premesse che si contraddicono segue qualunque cosa. Un controllo negativo dice che la dimostrazione
pubblicata usa una premessa; l'ADR 0001 gli vieta di dire di più. Un primo tentativo di riferire su
entrambi i punti leggeva gli enunciati come testo. Non vedeva le ipotesi dentro le strutture, le istanze e le
conclusioni quantificate, e prendeva nomi di teoremi per modelli. Non è stato pubblicato.

## Decisione

1. **L'enunciato è letto dalla libreria elaborata**, non dal sorgente. Le premesse sono le sue ipotesi,
   comprese quelle di una conclusione quantificata e i campi di una struttura. Per una riga con verdetto
   INCONSISTENTE il cui teorema termina con "non X", anche le parti di X sono premesse.
2. **I teoremi di una riga sono elencati** in `tools/ablation.tsv`. Non sono indovinati dal verdetto.
   La parola accanto a un teorema è quella del teorema: una riga detta INCONSISTENTE può poggiare su un lemma
   VALIDO. Un teorema elencato come INCONSISTENTE le cui premesse hanno un modello è un errore dell'elenco, e
   lo strumento fallisce.
3. **Della ricerca non ci si fida.** Un modello o una dimostrazione conta solo quando il kernel di Lean
   l'ha accettato, sui soli tre assiomi standard. Un modello dice: queste premesse
   valgono e (senza una di esse) questa conclusione manca.
4. **Le parole**, nessuna delle quali è un verdetto:

| parola | che cosa dice | che cosa c'è dietro |
|---|---|---|
| NEEDED (necessaria) | le altre premesse non implicano la conclusione | un modello verificato |
| IDLE (superflua) | le altre premesse implicano la conclusione | una dimostrazione verificata |
| TOGETHER (insieme) | tutte le premesse possono valere | un modello verificato |
| CONTRADICTORY (contraddittorie) | le premesse non possono valere tutte | una dimostrazione verificata |
| UNKNOWN (non si sa) | nulla: nessun modello fino a `k` elementi per tipo, nessuna dimostrazione trovata | i limiti della ricerca |
| OUT OF REACH (fuori portata) | nulla: la ricerca non sa porre la domanda | il motivo, nel rapporto |

5. **Le cinque parole dei verdetti non cambiano**, e lo strumento non cambia alcun verdetto. Ciò che trova
   su una riga è letto da una persona, che decide se la pagina deve dire qualcosa.
6. **Il rapporto è nel repository**, e la CI fallisce quando la libreria ne dà un altro.

## Limiti

- NEEDED vale per l'enunciato così come è formalizzato e per le altre premesse elencate con quella. Non dice
  che a un autore non basterebbe una premessa più debole.
- IDLE è giudicato una premessa per volta e in logica classica: di due premesse che si ripetono ciascuna è
  IDLE, e non si possono togliere entrambe. In una riga sulla logica intuizionista una premessa come "Q o non
  Q" qui è IDLE, benché la riga riguardi proprio il fare a meno del terzo escluso.
- TOGETHER dice che le premesse non si contraddicono. Non dice che sono vere, né che il modello somiglia al
  mondo: molti modelli hanno un solo elemento.
- Ogni variabile di tipo riceve da 1 a 3 elementi, e una ricerca si ferma dopo un numero fisso di passi. Un
  numero è provato su 0, 1, 2 e sui numeri dell'enunciato con i loro vicini. Un quantificatore su tutti i
  numeri, le liste, le funzioni di funzioni e i predicati induttivi sono OUT OF REACH, e così un modello
  trovato di cui lo strumento non sa scrivere la verifica.
- Per un campo di una struttura, e per una parte di X in "non X", si tenta solo la verifica caso per caso, mai
  la ricerca generale di una dimostrazione. Lì "nessuna dimostrazione trovata" vuol dire che la ricerca
  generale non è stata tentata.
- Lo strumento controlla che una premessa tolta non valga nel modello trovato senza di essa, dato che il
  teorema è dimostrato. Questo scopre un enunciato letto male, dove la verifica si può scrivere.

## Conseguenze

Una riga che ha bisogno di una risposta che lo strumento non dà conserva il suo modello scritto a mano. Una
riga nuova richiede le sue righe in `tools/ablation.tsv` e il rapporto generato di nuovo:
`ABLATION_OUT=. lake env lean tools/Ablation.lean`.
