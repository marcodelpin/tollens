[English](0007-debate-map.md) | **Italiano**

# ADR 0007 - La mappa di un dibattito: che cosa può dire

- Stato: accettata
- Data: 2026-12-23
- Ambito: `tools/map.py`, `tools/SameForm.lean`, `tools/same-form.tsv`, la colonna `map` di `topics.tsv`, `<topic>/map.tsv`, `<topic>/map-parts.tsv`, `<topic>/MAP.it.md`, `<topic>/MAP-<part>.it.md`, `<topic>/map.argdown`, `docs/map.json`
- Precisa: [ADR 0004](0004-premise-ablation.it.md), [ADR 0005](0005-sources-as-data.it.md)

## Contesto

Un dibattito è distribuito su molti teoremi. Chi non conosce Lean non può vedere in un solo posto su quali premesse
le due parti si separano, né che cosa succede a una conclusione quando si rinuncia a una premessa. Un disegno mostra
entrambe le cose, e può anche ingannare: sembra una sentenza sulla questione, e un riquadro condiviso da due
argomenti sembra dimostrato uguale.

## Decisione

1. **La mappa è una vista.** La produce un programma da ciò che Lean ha già verificato, e non contiene risultati
   propri. Il controllo fallisce quando un file registrato è diverso da quello che i dati danno.
2. **Una persona scrive un solo file**, `<topic>/map.tsv`: una frase breve per riquadro, in inglese e in italiano, e quali
   premesse contano come una sola. Tutto ciò che contiene è dichiarato. Ogni premessa e ogni conclusione dei
   teoremi elencati ha una riga.
3. **Uno scontro è un teorema.** È disegnato solo per un teorema elencato come INCONSISTENTE con la parola CONTRADICTORY, ed è
   unito a tutte le sue premesse. Nessuna linea nasce dal fatto che due premesse hanno lo stesso nome o sembrano opposte.
4. **Anche una freccia è un teorema**, e porta la parola del rapporto di ablazione per quella premessa, oppure dice
   quante premesse non sono disegnate.
5. **"La stessa premessa" lo diciamo noi; Lean verifica solo la forma.** Per ogni due premesse in un riquadro, `tools/SameForm.lean`
   chiede se un enunciato diventa l'altro rinominando le sue variabili una a una: mai una variabile in un valore, mai due
   variabili in una, e una sola rinominazione per tutte le coppie degli stessi due teoremi. Le risposte sono in `tools/same-form.tsv`,
   che `verify.sh` confronta con la libreria. Una coppia di forma diversa è rifiutata, a meno che la mappa non dica `= different form` nella
   riga che differisce; in quel caso la pagina lo mostra. La pagina stampa i nomi cambiati, dice che il significato è dichiarato da noi e
   mette fianco a fianco i commenti dei due file Lean. Un repository senza quel file tiene la sua mappa, e la pagina dice che la forma
   non è verificata. Un riquadro non può unire premesse di
   due parti, due elementi dello stesso teorema, o una premessa e una conclusione.
6. **Una premessa ha due posizioni, ammessa e messa da parte.** Non esiste la posizione "negata". Le risposte sono SEGUE, RESTA APERTA, NON
   POSSONO VALERE TUTTE, POSSONO VALERE INSIEME e NON STUDIATO, e vengono da due elenchi per teorema:
   - insiemi di premesse di cui è dimostrato che bastano: tutte, tutte tranne una che è IDLE, e tutte tranne più d'una quando è dimostrato che non servono insieme;
   - insiemi che valgono in un modello in cui la conclusione non vale: tutte tranne una che è NEEDED, oppure tutte tranne quella che
     un controllo negativo toglie, quando il controllo nomina un modello scritto a mano.

   Se un insieme ne contiene uno che basta, la conclusione segue; se è contenuto in uno con un modello, resta aperta; ogni
   altro caso è NON STUDIATO.
7. **Una parte non ha colore.** Colore e bordo segnano uno scontro, una premessa che vi appartiene e una premessa aggiunta da
   noi. Le parole vero, falso, sbagliato e confutato compaiono solo nella frase fissa che dice che cosa non significa
   mettere da parte una premessa.
8. **Chi ha scritto il testo non è sempre chi sostiene la premessa.** Una sentenza riferisce le tesi di altri. Chi la sostiene si
   legge nell'etichetta del commento Lean (`[Court's premise]`), una riga `holder` di `map.tsv` dà il nome mostrato in ciascuna
   lingua, e una premessa ricostruita che non risulta sostenuta da nessuno è mostrata come una lettura nostra. Due etichette in un
   commento (`[Lange's premise] [Mises's premise]`) dicono che la sostengono entrambi: il riquadro li nomina tutti e due, e in uno
   scontro fra loro non è disegnato come conteso. Una premessa che il registro dà come attribuita è mostrata con chi la sostiene e con
   il testo in cui si legge ("Mises 1920, come riportato in Lange 1938"); una riga `text` di `map.tsv` dà a un testo il suo nome breve.
9. **Uno scontro non è sempre un disaccordo fra due parti.** Le parti si separano quando nessuno, da solo, sostiene tutte le premesse
   dello scontro che sono attribuite a qualcuno. Uno scontro dentro un solo autore, o fra un autore e una lettura nostra, sta sotto un
   titolo a parte.
   Quando una premessa dello scontro non è attribuita a nessuno, la pagina dice soltanto che la mappa non nomina due parti: chi è in
   disaccordo lì non si ricava dai dati, e il testo può nominarlo.
10. **Una mappa può non avere parti.** Quando nessuna premessa è attribuita a qualcuno, la pagina lo dice: elenca gli scontri, le
    premesse messe da parte e le schede, e non parla di parti. Una stessa persona può sostenere premesse ai due capi di uno scontro.
11. **Una fonte può essere registrata nell'altro repository**, quello che `elsewhere` in `repo.tsv` nomina. La pagina la elenca con un
    link alla sua pagina di là. Una fonte che il registro dà come non letta è mostrata come indicata e non letta, mai come se
    affermasse la premessa.
12. **Una conclusione nomina tutto ciò su cui poggia.** Il riquadro dà chi ne sostiene le premesse e poi, per regola, il resto: una
    premessa nostra, un esempio, i testi di altri, ciò che è ammesso per il caso, un fatto preso senza fonte, una premessa senza fonte dichiarata. Non si contano una
    definizione senza fonte, né una premessa letta in un testo di chi è già nominato. Una conclusione le cui premesse non sono attribuite
    a nessuno conserva la sola parola "Conclusione". La frase del riquadro, scritta da una persona, non lo ripete.
13. **Una condizione di un esempio appartiene all'esempio.** Il commento nomina l'autore (`(McMahan's example, as reported in F0168)`,
    sotto l'etichetta `[fact, stipulated]`), e il riquadro dice di chi è l'esempio e dove è riportato. L'autore non risulta per questo
    sostenere la premessa: una condizione posta per un esempio non è una tesi. Una condizione che non nomina nessuno resta "ammessa per il caso".
14. **Un caso senza alcun testo nominato ha un'etichetta sua**, `[condition of the case]`. È mostrato come "ammessa per il caso, non una
    nostra tesi", e un commento con questa etichetta che nomina un testo è rifiutato. Una tesi sul mondo registrata come fatto senza
    fonte è un'altra cosa, e ha altre parole: "presa come fatto, senza fonte; non una nostra tesi". La legenda spiega quella delle due
    che la pagina usa, o entrambe.
15. **Una mappa senza scontri verificati non ha una sezione su dove le parti si separano.** L'apertura dice che nulla di ciò che contiene è
    uno scontro, e che questo non dimostra che i testi siano d'accordo. La scheda di un teorema senza premesse con un nome dice che è
    dimostrato a partire dalle definizioni del suo enunciato, e che se queste descrivano bene il caso non si decide lì.
16. **Il titolo di una fonte segue la lingua della pagina** quando `tools/sources.tsv` ne ha la riga italiana (colonna `title_it`,
    facoltativa). Le sue parole devono trovarsi nel registro o in una pagina italiana del repository. Senza di essa il titolo resta quello del registro.
17. **Una mappa lunga si può dividere per domanda.** La mappa di un tema con 40 teoremi era una sola pagina di 1753 righe. Un file accanto a
    `map.tsv`, `map-parts.tsv`, dà a ogni sezione un codice, un titolo nelle due lingue e i suoi teoremi; un repository che non lo ha
    conserva gli stessi byte.
    - Il titolo è una domanda. Lo strumento ne rifiuta uno senza punto interrogativo, o con una parola da verdetto; che non presupponga
      una risposta e non usi le parole di una parte lo giudica una persona.
    - Ogni teorema ha la sua scheda in una sola sezione. Una seconda sezione può nominarlo in una riga apposita (`also`), e allora rimanda
      alla scheda. Il controllo fallisce su un teorema che non sta in alcuna sezione, o che sta in due senza quella riga.
    - `MAP.it.md` diventa un indice: che cos'è la mappa, le domande con i collegamenti e i numeri, la legenda, il totale. La pagina di una
      sezione ripete l'apertura, la legenda e le frasi fisse, perché chi legge può arrivare lì per prima cosa.
    - Una premessa che sta in teoremi di due sezioni ha il suo riquadro su entrambe le pagine, e la sua riga nella tabella delle premesse
      messe da parte dà ogni teorema in cui compare. Così uno scontro è mostrato in una sezione e collegato dall'altra. Un punto conserva il
      numero che ha nella mappa intera.
    - In un elenco di collegamenti una conclusione non è mai scritta da sola: lontano dalla sua scheda si leggerebbe come una tesi della pagina.
    - Una pagina dice soltanto di sé stessa, non del dibattito, che nulla di ciò che contiene è uno scontro.
    - `docs/map.json` e `map.argdown` restano interi. Il primo elenca anche le sezioni.

## Limiti

- La divisione in sezioni è nostra. Un'altra potrebbe mettere fianco a fianco due teoremi che questa tiene separati; nessun risultato ne dipende.

- La forma è confrontata segno per segno: `H < 8` e `8 > H` contano come diverse, e nessuna definizione è aperta. Una premessa che è una
  sola variabile (`rejected : Rejected2011`) ha la forma di ogni altra premessa di quel tipo: lì la verifica non dice nulla, e la pagina lo dice.
- Le rinominazioni si confrontano fra due teoremi alla volta, non in catena attraverso un terzo.
- Due fatti atomici scambiati allo stesso modo in due teoremi superano ogni controllo. Lo mostrano solo le frasi e i commenti.
- Due premesse che sono IDLE una alla volta possono fare ciascuna il lavoro dell'altra. `tools/Ablation.lean` pone a Lean la domanda per ogni
  loro insieme (al massimo 6 premesse) e scrive le risposte in `tools/switch-report.tsv`; un repository senza quel file mostra quegli
  stati come NON STUDIATI, e lo stesso vale per un insieme su cui la ricerca non ha dato risposta. A questa data un solo teorema
  pubblicato ha insiemi così, A0146, con 4 stati.
- Che un modello scritto a mano risponda per una premessa è letto dal controllo negativo. Lo strumento controlla che il controllo tolga
  solo quella premessa, lasci le altre parola per parola, e che il modello sia un teorema. Non controlla che il modello sia adatto.
- L'autore di un esempio è letto da una sola forma di parole del commento, subito dopo una parentesi aperta. In qualsiasi altra forma non è
  visto, e il riquadro mostra la premessa come prima.
- Un nome usato dalle due parti dentro lo stesso teorema è letto come una cosa sola. La pagina lo dice, e non elenca i nomi.
- Ogni punto ha il suo diagramma, da sinistra a destra, di al massimo 9 riquadri (24 quando il punto è uno solo): i tre
  punti del primo dibattito in un solo disegno erano larghi quattro volte una pagina di GitHub.
- A questa data 188 teoremi di questo repository hanno una premessa con un nome: dei loro 2780 stati 1692 hanno una risposta e
  1088 sono NON STUDIATI (`python3 tools/map.py states`).

## Conseguenze

Un tema ha una mappa quando ha un `map.tsv` e il suo percorso nella colonna `map`; un `map-parts.tsv` accanto è facoltativo; la sua colonna `sources` deve essere `yes`. La colonna è
facoltativa: un repository che non la ha funziona come prima. Dopo una modifica a un teorema, a un commento o a una
frase, `python3 tools/map.py --write` rifà i file, e la differenza si legge prima del commit.
