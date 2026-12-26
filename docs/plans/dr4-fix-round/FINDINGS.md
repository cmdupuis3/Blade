# Findings of the DR4 fix round (bugs met along the way that have NO ledger row)

Read this before you report or fix an incidental bug. The first lane to enter a bug owns it.
Append only; never rewrite another lane's entry. Format:

```
## <short title>            (<lane>, <time>)
what: <one or two sentences: the construct, the wrong outcome, the right one>
repro: <the smallest program, a few lines>
on master too: yes / no / not checked
fixing: yes (<lane>) / no, recorded as G<id>
seen too: <lanes that met it later, one per line>
```

---

