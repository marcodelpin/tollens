[English](0007-debate-map.md) | **Italiano**

# ADR 0007 - La mappa di un dibattito: che cosa può dire

- Stato: accettata
- Data: 2026-12-23
- Ambito: `tools/map.py`, la colonna `map` di `topics.tsv`, `<topic>/map.tsv`, `<topic>/MAP.it.md`, `<topic>/map.argdown`, `docs/map.json`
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
5. **"La stessa premessa" lo diciamo noi.** Oggi Lean non lo verifica: né la forma dei due enunciati, né il loro
   significato. La pagina lo dice e mette fianco a fianco i commenti dei due file Lean. Un riquadro non può unire premesse di
   due parti, due elementi dello stesso teorema, o una premessa e una conclusione.
6. **Una premessa ha due posizioni, ammessa e messa da parte.** Non esiste la posizione "negata". Le risposte sono SEGUE, RESTA APERTA, NON
   POSSONO VALERE TUTTE, POSSONO VALERE INSIEME e NON STUDIATO, e vengono da due elenchi per teorema:
   - insiemi di premesse di cui è dimostrato che bastano: tutte, e tutte tranne una che è IDLE;
   - insiemi che valgono in un modello in cui la conclusione non vale: tutte tranne una che è NEEDED, oppure tutte tranne quella che
     un controllo negativo toglie, quando il controllo nomina un modello scritto a mano.

   Se un insieme ne contiene uno che basta, la conclusione segue; se è contenuto in uno con un modello, resta aperta; ogni
   altro caso è NON STUDIATO.
7. **Una parte non ha colore.** Colore e bordo segnano uno scontro, una premessa che vi appartiene e una premessa aggiunta da
   noi. Le parole vero, falso, sbagliato e confutato compaiono solo nella frase fissa che dice che cosa non significa
   mettere da parte una premessa.

## Limiti

- Due fatti atomici scambiati allo stesso modo in due teoremi superano ogni controllo. Lo mostrano solo le frasi e i commenti.
- Due premesse che sono IDLE una alla volta sono NON STUDIATE insieme: ciascuna può fare il lavoro dell'altra.
- Che un modello scritto a mano risponda per una premessa è letto dal controllo negativo. Lo strumento controlla che il controllo tolga
  solo quella premessa, lasci le altre parola per parola, e che il modello sia un teorema. Non controlla che il modello sia adatto.
- Un nome usato dalle due parti dentro lo stesso teorema è letto come una cosa sola. La pagina lo dice, e non elenca i nomi.
- Ogni punto ha il suo diagramma, da sinistra a destra, di al massimo 9 riquadri (24 quando il punto è uno solo): i tre
  punti del primo dibattito in un solo disegno erano larghi quattro volte una pagina di GitHub.
- A questa data 188 teoremi di questo repository hanno una premessa con un nome: dei loro 2780 stati 1692 hanno una risposta e
  1088 sono NON STUDIATI (`python3 tools/map.py states`).

## Conseguenze

Un tema ha una mappa quando ha un `map.tsv` e il suo percorso nella colonna `map`; la sua colonna `sources` deve essere `yes`. La colonna è
facoltativa: un repository che non la ha funziona come prima. Dopo una modifica a un teorema, a un commento o a una
frase, `python3 tools/map.py --write` rifà i file, e la differenza si legge prima del commit.
