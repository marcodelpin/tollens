[English](0002-verifier-scope.md) | **Italiano**

# ADR 0002 - L'ambito del verificatore: errori in buona fede, non modifiche costruite ad arte

- Stato: accettata
- Data: 2026-12-09
- Ambito: `verify.sh`, i controllori in `tools/` e la sezione Limiti del README principale
- Precisa: [ADR 0001](0001-verifier-contract.it.md)

## Contesto

L'ADR 0001 ha reso rigoroso il controllore delle righe e ha elencato che cosa garantisce
`ALL VERIFIED`. Una revisione esterna della versione successiva ha poi costruito modifiche che
lasciano verde ogni controllo pur cambiando ciò che una pagina mostra o dice. Si dividono in due
gruppi.

1. **Sviste che un autore attento può commettere.** Un nome di teorema qualificato che salta un
   namespace (`Classics.spinoza_p7` per `Classics.Spinoza.spinoza_p7`) veniva accettato. Una cella
   di verdetto italiana ridotta al suo codice (`INCONSISTENT (CN1)`) passava come qualificata,
   perché le lettere del codice contavano come parole. Cancellare il commento di una premessa di
   fatto senza fonte poteva alzare il livello di profondità quando un altro teorema dello stesso
   file etichettava un binder con lo stesso nome. L'estremo di un intervallo giuridico (`13-20`
   scritto `13-29` in una lingua) non veniva confrontato. E `verify.sh` eseguiva uno solo dei file
   di test unitari, così un test rosso negli altri non fermava l'esecuzione.
2. **Modifiche fatte per superare i controlli.** Una riga spostata in un blocco di codice recintato
   e rientrato, una barra verticale con escape dentro una cella, un intervallo di codici di teoremi
   rovesciato o lacunoso (`N4-N2`, `X1-X103` con dichiarati solo i due estremi), una dichiarazione
   messa davanti a un controllo perché il suo errore fornisca il fallimento atteso, un teorema di
   controllo il cui nome contiene soltanto la parola `control`, una riga rientrata a mano o aperta
   da un tag HTML, una voce del registro spostata in un commento HTML. Nessuna di queste è una
   svista che un autore attento commette scrivendo una riga; ognuna richiede qualcuno che conosce
   il controllore e scrive contro di esso.

Chiudere il secondo gruppo uno schema alla volta trasformerebbe i controllori in un parser
Markdown e in un front end di Lean, e ogni schema chiuso lascia aperto il successivo.

## Decisione

1. **`verify.sh` è un controllo contro gli errori di registrazione in buona fede di un autore
   attento.** Verifica che id, citazioni, parole chiave del verdetto, percorsi nelle intestazioni
   degli snippet, classi dei controlli, prove della profondità e legami delle righe giuridiche
   concordino fra i file e fra le due lingue. I suoi controlli leggono il testo per schemi: ciascuno
   coglie le sviste per cui è stato scritto, e la sezione Limiti del README elenca quelle che si sa
   sfuggire; non promette di cogliere ogni svista in buona fede. Non è una protezione contro
   modifiche costruite per superarlo.
2. **Lean verifica le dimostrazioni.** Uno snippet che compila dimostra i suoi teoremi dalle sue
   premesse. Un controllo `proof-only` respinto mostra che la dimostrazione dipende da ciò che il
   controllo cambia: la premessa che toglie oppure, dove il teorema non ha premesse (un fatto
   calcolato, un contromodello), la forma opposta che afferma; un controllo `model:` respinto mostra
   una proprietà del modello o contromodello che nomina, e può non togliere alcuna premessa (la
   colonna `claim` di `tools/controls.tsv` dice di quale tipo è un controllo). Questa parte non
   dipende dai controllori in `tools/`.
3. **Nulla di automatico verifica che il testo di una riga dica ciò che il suo teorema enuncia.**
   Se una posizione è descritta in modo equo, se un qualificatore, una negazione o un numero in una
   frase appartengono all'affermazione a cui sono legati, e se una premessa è formulata come si
   intende, lo verificano delle persone. La riga e il suo snippet sono entrambi pubblici perché
   questo confronto si possa fare.
4. **Le sviste del gruppo 1 sono corrette ora**, ciascuna con un test unitario che fallisce sulla
   svista e passa dopo la correzione: un nome qualificato deve essere un suffisso contiguo del nome
   dichiarato; i codici vengono tolti prima di confrontare i qualificatori italiani e inglesi; le
   righe di etichetta di un teorema sono le righe di commento sopra di esso o fra i suoi binder,
   così una premessa il cui commento è cancellato conta come non etichettata e non alza la
   profondità finché un commento nomina il suo teorema o un'altra sua ipotesi è etichettata;
   entrambi gli estremi di un intervallo numerico in una riga giuridica vengono confrontati fra le
   lingue (un estremo con lettera no, vedi la decisione 7);
   `verify.sh` esegue ogni `tools/test_*.py` e fallisce su qualunque test rosso. Una revisione
   successiva ha trovato altre sviste dello stesso gruppo, corrette allo stesso modo: ogni teorema è
   controllato sui propri binder, anche dietro un attributo o un modificatore (`protected theorem`)
   e quando due namespace dichiarano lo stesso nome breve; un'etichetta su una riga di commento a sé
   fra i binder conta, e i binder del teorema precedente chiudono la finestra; ogni verdetto di una
   cella deve avere parole proprie dopo di sé (se quelle parole lo qualifichino non è verificato), e
   `or`/`o` uniscono due codici nelle due lingue (un codice dopo una virgola seguita da congiunzione
   viene perso); le celle
   Teoremi delle due lingue riportano gli stessi nomi, scritti allo stesso modo; un intervallo
   giuridico che termina dopo una sottosezione (`312(1)-317`), una disposizione con lettera (`243B`;
   un codice con prefisso letterale come `L2212-1` è confrontato solo dopo il trattino) e un ordinale
   italiano (`13a-20a settimana`) sono letti per intero; un id di fonte conta solo se
   `ids.tsv` lo registra.
5. **Gli schemi del gruppo 2 sono fuori ambito e registrati come rinviati.** Sono elencati nella
   sezione Limiti del README come classi di lacune, senza data di rilascio.
6. **Una riprogettazione successiva è registrata con il suo innesco.** La riprogettazione genera le
   righe delle tabelle da dati strutturati (un record per argomentazione: id, parole chiave del
   verdetto, dichiarazioni citate, qualificatori, numeri) e controlla una pagina rigenerandola e
   confrontando, così che una riga non possa dire ciò che il suo record non contiene. Si avvia
   quando una svista in buona fede in una riga o in una citazione arriva in una versione pubblicata
   nonostante i controlli.

7. **I controlli per schemi non vengono estesi ancora prima della riprogettazione.** Una terza
   revisione ha trovato che le correzioni della seconda avevano chiuso alcune sviste e ne avevano
   aperte altre: tre input che un autore attento può scrivere, prima accettati, venivano poi
   respinti (un nome qualificato in una sola cella Teoremi, un qualificatore posto prima della sua
   parola chiave, un intervallo italiano scritto in parole). I controlli leggono testo libero per
   schemi, e ogni schema aggiunto ha un proprio margine. Fino alla riprogettazione della decisione
   6, una svista che i controlli non colgono o respingono a torto viene aggiunta ai limiti noti nel
   README; è corretta nel codice solo quando contraddice una riga o una pagina pubblicata.

## Conseguenze

- La sezione Limiti del README dice che cosa verifica Lean, che cosa verifica `verify.sh` e che
  cosa nessuno verifica automaticamente, ed elenca le classi di lacune rinviate senza promettere
  una data.
- Un rilievo di revisione contro i controllori viene prima classificato: una svista che un autore
  può commettere si corregge con un test che fallisce su di essa quando contraddice una riga o una
  pagina pubblicata, e altrimenti entra nei limiti noti del README (decisione 7); una modifica che
  richiede di conoscere il controllore si aggiunge alle classi rinviate, a meno che mostri che passa
  anche una svista in buona fede.
- Il conteggio di copertura delle premesse (`python3 tools/claims.py coverage`) resta una guida per
  la revisione. Conta le ipotesi i cui nomi le pagine non menzionano; una pagina può enunciare una
  premessa con altre parole, quindi il conteggio non misura le premesse davvero omesse.
