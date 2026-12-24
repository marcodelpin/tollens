[English](0009-whose-step.md) | **Italiano**

# ADR 0009 - Di chi è il passo, quando una conclusione non segue

- Stato: accettata
- Data: 2026-12-24
- Ambito: `tools/steps.tsv`, `tools/steps.py`, le pagine `docs/STEPS.md` e `docs/STEPS.it.md`, un passaggio di `verify.sh`
- Precisa: [ADR 0001](0001-verifier-contract.it.md), [ADR 0005](0005-sources-as-data.it.md)

## Contesto

INVALID si dice di un insieme di premesse e di una conclusione. Su una pagina sta accanto al nome di un autore, e chi legge lo prende
per un rilievo su quell'autore. In diverse righe è l'autore stesso ad avere segnalato la lacuna: Hume su essere e dover essere,
Nietzsche sull'origine di un valore. In altre nessun testo enuncia il passo nella forma che Lean ha verificato: l'abbiamo scritta noi.
Nessuna scheda diceva quale fosse il caso.

## Decisione

1. **Una riga per ogni teorema citato come INVALID**, in `tools/steps.tsv`: la riga del registro, il teorema, di chi è il passo, la
   fonte, il brano, il passo in parole semplici, una nota, e i teoremi della stessa riga del registro in cui la conclusione segue una
   volta aggiunta una premessa. Ogni frase è scritta nelle due lingue.
2. **Tre valori, chiesti in quest'ordine.** Si registra il primo che vale.
   - `text`: nei brani letti il testo trae questa conclusione da queste premesse e non ne dichiara altre. Nel dubbio questo valore non
     si usa, e porta sempre una nota.
   - `pointed`: è il testo stesso a dire che queste premesse non danno la conclusione. Dove lo dice con parole diverse dalle nostre, la
     nota comincia con "Lettura nostra".
   - `ours`: nessun testo letto qui enuncia il passo in questa forma. Non ha né fonte né brano.
3. **Il valore è nostro, la forma è controllata.** `tools/steps.py`, eseguito da `verify.sh`, accetta una riga solo se la riga del
   registro e il teorema esistono, il teorema è segnato INVALID nel suo snippet, la fonte è registrata, ci sono le due lingue,
   nessuna frase contiene una parola che giudica, e ogni premessa aggiunta è una di quelle che il rapporto di Lean ha per quel teorema.
   Una fonte registrata come non letta non può reggere il valore `text` né `pointed`.
4. **Una riga del registro che si apre con INVALID deve avere le sue schede**, e una riga con una scheda ne ha una per ogni suo teorema
   segnato INVALID. Gli altri teoremi INVALID sono contati ed elencati nella pagina, e non fermano nulla.
5. **La pagina è generata** dalla tabella. `verify.sh` si ferma quando le due differiscono.
6. **Un repository senza la tabella** è letto come prima.

## Conseguenze

- Nove righe si aprono con INVALID: otto qui, con 12 teoremi (`pointed` 11, `ours` 1, `text` nessuno), e una in tollens-debates, A0017,
  con 4 teoremi, tutti `ours`. Gli altri teoremi segnati INVALID, 32 qui e 15 là, sono elencati come ancora senza risposta.
- Non cambia alcun teorema, verdetto o profondità. La rilettura dei brani ha portato a correzioni nella pagina dei classici, e a
  parole nuove per A0017 in quella sull'aborto.
- Una nuova riga che si apre con INVALID non può essere pubblicata senza dire di chi è il passo.

## Limiti

- Il programma non può sapere se il brano compie il passo o dice che la conclusione non segue. È una lettura, fatta da una persona.
- Un altro brano dello stesso testo, che la riga non legge, può dichiarare la premessa che manca. Può dichiararla anche una domanda, un
  esempio o un'ironia.
- `ours` dice che nessun testo letto qui enuncia il passo in questa forma. Non dice che nessuno lo sostenga.
- Nessun programma controlla che il teorema sia una forma fedele del brano ([README](../../README.it.md#limiti)).
- Un teorema con un contromodello il cui commento non ha né la parola INVALID né la parola countermodel non deve avere una scheda, e il
  conteggio non lo comprende.
- L'elenco delle parole che giudicano coglie parole, non un tono. Il commento di un teorema e la sua scheda sono scritti entrambi a
  mano, e possono divergere.
