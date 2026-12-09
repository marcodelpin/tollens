[English](README.md) | **Italiano**

# Libero arbitrio - l'argomento della conseguenza e le repliche compatibiliste

Stato dell'analisi: profondità 3: 6 righe (criteri soddisfatti singolarmente, su 6 righe: fonte per ogni premessa 6, obiezioni e repliche 6, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/FreeWill/Consequence.lean`, un blocco per
riga (A0130-A0135); ogni riga ha uno snippet autonomo `free-will/snippets/<id>.lean` e un controllo
negativo `free-will/controls/<id>_control.lean`.

L'argomento della conseguenza a favore dell'incompatibilismo (van Inwagen 1983), in sintesi: se il
determinismo è vero, i nostri atti sono conseguenze delle leggi di natura e di eventi del passato
remoto; non dipende da noi che cosa accadde prima della nostra nascita, né quali siano le leggi;
quindi non dipendono da noi nemmeno le loro conseguenze. La sua forma modale (il "terzo
argomento") usa un operatore N, "p, e nessuno ha, o ha mai avuto, alcuna scelta sul fatto che p",
e due regole: Alpha (da "necessariamente p" si inferisce N p) e Beta (da N p e N (p -> q) si
inferisce N q). Qui l'argomento è scritto prima per qualunque operatore che obbedisca alle due
regole; poi a N si dà una semantica, nella quale il risultato pubblicato che Beta non è valida è
riprodotto come contromodello; poi la riparazione e due repliche compatibiliste sono scritte come
insiemi di premesse alternativi. Un verdetto dice che cosa segue da quali premesse; non dice mai
quale parte abbia ragione.

## Semantica di N

I mondi sono un tipo, una proposizione è un predicato sui mondi, "necessariamente p" è la verità in
ogni mondo. Nella semantica delle scelte (A0131-A0133) ogni atto disponibile all'agente è in
relazione con i mondi che possono risultare dal compierlo (una relazione tra atti e mondi, alla
Kripke); N p vale quando p è vera di fatto e nessun atto disponibile garantisce che p sia falsa,
cioè ogni atto ha un esito possibile in cui p vale. Con esattamente un esito per atto, N p dice che
p vale nel mondo attuale e nell'esito di ogni atto. Questo è un box normale sugli esiti degli atti
solo quando il mondo attuale è tra quegli esiti: altrimenti p può valere in ogni esito ed essere
falsa nel mondo attuale, e allora il box è vero e N p falso. A0132 prova Beta separatamente per le
due letture, esiti unici e box normale. Il modello ha un solo agente: "nessuno" è letto come
"questo agente", il che basta per un contromodello. La replica di Lewis (A0134) usa il mondo più
vicino in cui un atto è compiuto, funzione dell'atto: un controfattuale "se l'agente facesse a,
allora p" è vero quando p vale in quel mondo. Il modello dell'analisi condizionale (A0135) nomina un
solo mondo, il più vicino in cui l'agente sceglie di alzare la mano, e controlla che lì l'agente
la alzi; non dà una semantica generale dei controfattuali.

## Gli insiemi di premesse

| id | argomento | verdetto (Lean) | premessa che decide |
|----|-----------|-----------------|---------------------|
| A0130 | L'argomento della conseguenza (van Inwagen 1983, terzo argomento): regola Alpha, regola Beta, N (passato remoto), N (leggi), determinismo (il passato remoto e le leggi implicano P) | VALIDO: N P, per qualunque operatore N che obbedisca ad Alpha e Beta (`FW1_consequence_argument`); senza Beta il modello della moneta di A0131 soddisfa ogni altra premessa e falsifica N P (`FW2_argument_countermodel`) | la regola Beta, bersaglio dell'obiezione di A0131; la fissità delle leggi, bersaglio della replica di A0134 |
| A0131 | McKay e Johnson 1996: N nella semantica delle scelte; l'esempio della moneta (l'agente non lancia una moneta; un lancio può dare testa o croce, e nulla di ciò che l'agente fa stabilisce quale) | VALIDO: Alpha e Beta danno l'agglomerazione, da N p e N q si inferisce N (p e q) (`FW2_alpha_beta_agglomeration`); VALIDO: Alpha vale quando ogni atto ha un esito (`FW2_alpha_valid`); INVALIDO: l'agglomerazione (`FW2_agglomeration_countermodel`), Beta (`FW2_beta_countermodel`) e l'argomento di A0130 senza Beta (`FW2_argument_countermodel`) | un atto con più di un esito possibile (il lancio); a questa obiezione ad A0130 rispondono le repliche di A0132 e A0133 |
| A0132 | Replica dalla parte incompatibilista: N letto con al più un esito per atto, o, come lettura separata, un box normale su una sola relazione di accessibilità (il box toglie la condizione che p valga nel mondo attuale) | VALIDO: Beta quando ogni atto ha al più un esito possibile (`FW3_beta_valid_one_outcome`); VALIDO: Beta per un box normale, l'assioma K (`FW3_beta_valid_box`) | se ogni atto stabilisca il proprio esito: un atto aleatorio, come in A0131, è dove Beta fallisce |
| A0133 | La riparazione (Finch e Warfield 1998): la regola Beta 2 (da N p e "necessariamente p -> q" si inferisce N q) e la premessa congiunta N (passato remoto e leggi) | VALIDO: Beta 2 in ogni modello delle scelte, atti aleatori compresi (`FW4_beta2_valid`); VALIDO: l'argomento riparato (`FW4_repaired_argument`); INVALIDO: con N (passato remoto) e N (leggi) presi uno alla volta al posto della premessa congiunta (`FW4_separate_fixity_countermodel`) | la premessa congiunta N (passato remoto e leggi), che non segue dalle due premesse separate senza agglomerazione; è la replica all'obiezione di A0131 |
| A0134 | Lewis 1981, replica compatibilista: un miracolo locale subito prima dell'atto; il senso debole (capace di agire in modo che una legge sarebbe stata violata) e il senso forte (capace di violare una legge, o di fare qualcosa che ne causi la violazione) | CONSISTENTE: determinismo, un passato remoto fissato, nessun atto che violi una legge (le leggi fissate in senso forte) e un agente capace in senso debole di agire in modo che P sarebbe falsa; le leggi non sono fissate in senso debole (`FW5_local_miracle_model`); VALIDO (la risposta incompatibilista): con la premessa ponte "un atto il cui mondo più vicino viola una legge è o causa una violazione" la fissità forte dà quella debole, e nessun atto renderebbe falsa P (`FW5_bridge_restores`) | la premessa ponte dal senso forte al senso debole: la replica la respinge, la risposta ne ha bisogno |
| A0135 | L'analisi condizionale (Moore 1912, Ayer 1954): "capace di fare altrimenti" letto come "avrebbe fatto altrimenti se avesse scelto di farlo"; l'obiezione di Lehrer (1968) | CONSISTENTE: un passato che implica che l'agente non alza la mano, con l'agente che sceglie di alzarla e la alza nel solo mondo più vicino designato (`FW6_conditional_model`); INCONSISTENTE (l'obiezione): l'analisi, il condizionale, "si è capaci di fare solo ciò che si è capaci di scegliere" e un agente incapace di scegliere (`FW6_lehrer_objection`); CONSISTENTE: lo stesso insieme senza la premessa sulla scelta (`FW6_analysis_model`) | "si è capaci di fare solo ciò che si è capaci di scegliere", che l'obiezione aggiunge e l'analisi non concede |

### Le premesse a parole e le loro fonti

- **Alpha, Beta, la fissità del passato e delle leggi, il determinismo (A0130)**: van Inwagen 1983
  (F0160), capitolo 3, il terzo argomento, nella forma in cui lo enuncia di solito la letteratura che
  lo discute. Il determinismo è la tesi che il passato remoto e le leggi insieme implicano ogni
  verità; le due premesse di fissità sono dell'incompatibilista.
- **Agglomerazione e moneta (A0131)**: McKay e Johnson 1996 (F0161). L'agglomerazione è la regola "da
  N p e N q si inferisce N (p e q)"; l'esempio della moneta è loro. La semantica delle scelte per N
  è la lettura sotto cui il loro esempio è enunciato (nessun atto disponibile garantisce non-p); è
  una definizione di questa pagina, non una citazione.
- **Lettura come box (A0132)**: una definizione di questa pagina (un box di Kripke su una relazione);
  mostra quale proprietà degli atti usa il contromodello della moneta.
- **Beta 2 e la premessa congiunta (A0133)**: Finch e Warfield 1998 (F0162), nella forma in cui la
  regola è di solito enunciata: da N p e "necessariamente, p -> q" si inferisce N q.
- **Miracolo locale, senso debole e forte, ponte (A0134)**: Lewis 1981 (F0163). La premessa ponte è il
  passo incompatibilista dal senso debole al senso forte che Lewis respinge; la sua formulazione qui
  è di questa pagina. Il passato remoto e le leggi del modello sono illustrativi (due mondi).
- **Analisi condizionale, obiezione di Lehrer (A0135)**: Moore 1912 (F0164), Ayer 1954 (F0165), Lehrer
  1968 (F0166); l'agente incapace di scegliere è il tipo di caso di Lehrer (un'avversione patologica).

Nessuna delle opere nominate qui sopra è stata letta per questa pagina: le loro posizioni sono
scritte come le riporta di solito la letteratura sull'argomento della conseguenza, e la
formulazione esatta di una regola nella sua fonte può differire. Non si usano citazioni.

## Confronto con il risultato pubblicato

- **McKay e Johnson 1996** (F0161). A0131 riproduce il loro risultato come viene riportato: Alpha e Beta
  danno l'agglomerazione, e nell'esempio della moneta l'agglomerazione fallisce, quindi Beta non è
  valida sotto una lettura di N per cui l'esempio funziona. L'articolo non è stato letto per questa
  pagina, quindi il confronto è con il risultato riportato, non con l'articolo; non è contato come
  taratura.

## Che cosa Lean core non può esprimere fedelmente

- **Controfattuali.** A0134 usa un solo mondo più vicino per atto e A0135 un solo mondo designato; una semantica di
  Lewis-Stalnaker con ordinamenti di somiglianza e pareggi non è formalizzata, né lo è l'argomento
  di Lewis che un miracolo di divergenza rende il mondo più vicino di uno con un passato diverso.
- **"Nessuno" e il tempo.** Il modello ha un solo agente e nessun indice temporale; "ha, o ha mai
  avuto" è letto come "ha". Una versione con più agenti quantifica su di essi nello stesso modo.
- **Altre repliche.** Beta 2 ha i suoi critici (controesempi nella letteratura successiva) e ci sono
  altre repliche compatibiliste (i casi di Frankfurt, il nuovo disposizionalismo); qui non sono
  formalizzate.

## Come verificare

```
bash verify.sh                          # tutte le tabelle, quella del libero arbitrio per ultima
lean free-will/snippets/A0131.lean      # una riga
lake build                              # tutta la libreria, Proofs/FreeWill/Consequence.lean compreso
```
